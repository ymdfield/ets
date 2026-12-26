import Languages.SystemF.Safety.Value

/-! Show that for any finite evaluation prefix both sides advance or produce corresponding values.
`Safe` passes progress and isolation from Theorem 1 down to evaluation positions. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app

abbrev Head (x y : Expr) := WithST.dyn.Steps .eval (0,x) (0,y)

theorem arg {x y} (s : Head x y) (z : Expr) : Head (x ◃ z) (y ◃ z) :=
  s.under (D := WithST.dyn) (Demand.functionFrame z)

namespace Replay
private abbrev D := WithST.dyn
variable {i j : D.Mode} {a b c : D.Config i} {k : Nat}

def Safe (i : Mode) (x : Config i) :=
  ∀ {y}, D.Steps i x y →
    (Demand.ready i y = false → ∃ z, D.Step i y z) ∧
    ∀ {z u}, D.Tick access i y true z u → u = true

theorem Safe.after (h : Safe i a) (s : D.Steps i a b) : Safe i b :=
  fun t => h (s.trans t)

theorem Safe.inside (f : Demand.Frame i j) (h : Safe j (Demand.wrap f a)) : Safe i a := by
  intro x s
  obtain ⟨go,ok⟩ := h (s.under f)
  refine ⟨fun no => ?_,fun t => ok (.under f t)⟩
  obtain ⟨_,step⟩ := go (Demand.wrap_pending f no)
  obtain ⟨_,u,_⟩ := Demand.invert f (Demand.tick_of_step step) no
  exact ⟨_,u.step⟩

theorem Safe.root (h : Safe i a) (no : Demand.ready i a = false)
    (stop : ∀ p, Demand.focus i a = some p → Demand.ready p.mode p.arg = true) :
    ∃ b, D.root i a b := by
  obtain ⟨_,s⟩ := (h .refl).1 no
  exact ⟨_,Demand.root_of_step s stop⟩

def Far (i : Mode) : Nat → Config i → Prop
  | 0, _ => True
  | n+1, x => ∃ y, D.Step i x y ∧ Far i n y

theorem Far.weaken (h : Far i (k+1) a) : Far i k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,s,t⟩ := h
    exact ⟨_,s,ih t⟩

theorem Far.before (s : D.Steps i a b) (h : Far i k b) : Far i k a := by
  induction s with
  | refl => exact h
  | cons u _ ih => exact Far.weaken ⟨_,u,ih h⟩

theorem Far.under (f : Demand.Frame i j) (h : Far i k a) : Far j k (Demand.wrap f a) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,s,t⟩ := h
    exact ⟨_,.under f s,ih t⟩

theorem Far.bound {a : D.Config .eval} (h : D.Converges .eval a) : ∃ k, ¬ Far .eval k a := by
  obtain ⟨_,steps,v⟩ := h
  induction steps with
  | refl => exact ⟨1,fun ⟨_,s,_⟩ =>
      Demand.halt_of_ready (i := .eval) (Demand.final_value v) ⟨_,s⟩⟩
  | cons s _ ih =>
    obtain ⟨k,b⟩ := ih v
    exact ⟨k+1,fun ⟨_,t,u⟩ => b (step_unique t s ▸ u)⟩

def Plus (i : Mode) (a b : Config i) := ∃ c, D.Step i a c ∧ D.Steps i c b

theorem Plus.steps (s : Plus i a b) : D.Steps i a b :=
  let ⟨_,t,u⟩ := s; .cons t u

theorem Plus.after (s : Plus i a b) (t : D.Steps i b c) : Plus i a c :=
  let ⟨_,u,v⟩ := s; ⟨_,u,v.trans t⟩

theorem Plus.before (t : D.Steps i a b) (s : Plus i b c) : Plus i a c := by
  cases t with
  | refl => exact s
  | cons u v => exact ⟨_,u,v.trans s.steps⟩

theorem Plus.of_ne (s : D.Steps i a b) (ne : a ≠ b) : Plus i a b := by
  cases s with
  | refl => exact (ne rfl).elim
  | cons u v => exact ⟨_,u,v⟩

theorem Plus.under (f : Demand.Frame i j) (s : Plus i a b) :
    Plus j (Demand.wrap f a) (Demand.wrap f b) :=
  let ⟨_,u,v⟩ := s; ⟨_,.under f u,v.under f⟩

theorem Plus.far (s : Plus i a b) (f : Far i k b) : Far i (k+1) a :=
  let ⟨_,u,v⟩ := s; ⟨_,u,f.before v⟩

abbrev Long (k : Nat) (y : Expr) := Far .eval k (0,y)
abbrev More (x y : Expr) := Plus .eval (0,x) (0,y)
variable {x y : Expr}

theorem Long.arg (h : Long k y) (u : Expr) : Long k (y ◃ u) :=
  h.under (Demand.functionFrame u)

theorem More.arg (h : More x y) (u : Expr) : More (x ◃ u) (y ◃ u) :=
  h.under (Demand.functionFrame u)

end Replay
end Languages.SystemF.WithST.NoStrict
