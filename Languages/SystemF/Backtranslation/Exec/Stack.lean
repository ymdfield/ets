import Languages.SystemF.Backtranslation.Eval.Outcome
import Languages.SystemF.Backtranslation.Heap.Actions

/-! Continuations while executing the left operand of `bind`. The first function receives the next
return value; the remaining sequence executes the action it returns. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {P : Family I 0} {r n m j k : Nat} {H G : Heap 0}
  {x y f : Expr} {fs : List Expr} {X K : Family (Index I) 0}

def stack : List Expr → Expr → Expr
  | [], x => x
  | f::fs, x => stack fs (bindM x f)

theorem Safe.stack (h : Safe (.exec r) (n,H,Replay.stack fs x)) : Safe (.exec r) (n,H,x) := by
  induction fs generalizing x with
  | nil => exact h
  | cons f fs ih =>
    exact @Safe.inside (.exec r) (.exec r) (n,H,x) (.inr (.underBind r f)) (ih h)

theorem stack_steps (fs : List Expr) (s : WithST.dyn.Steps (.exec r) (n,H,x) (m,G,y)) :
    WithST.dyn.Steps (.exec r) (n,H,stack fs x) (m,G,stack fs y) := by
  induction fs generalizing x y with
  | nil => exact s
  | cons f fs ih =>
    exact ih (x := bindM x f) (y := bindM y f)
      (s.under (D := WithST.dyn) (i := .exec r) (j := .exec r) (.inr (.underBind r f)))

theorem Plus.stack (fs : List Expr) (s : Plus (.exec r) (n,H,x) (m,G,y)) :
    Plus (.exec r) (n,H,Replay.stack fs x) (m,G,Replay.stack fs y) := by
  induction fs generalizing x y with
  | nil => exact s
  | cons f fs ih =>
    exact ih (x := bindM x f) (y := bindM y f) (s.under (j := .exec r) (.inr (.underBind r f)))

theorem Far.stack (fs : List Expr) (s : Far (.exec r) k (n,H,x)) :
    Far (.exec r) k (n,H,Replay.stack fs x) := by
  induction fs generalizing x with
  | nil => exact s
  | cons f fs ih =>
    exact ih (x := bindM x f) (s.under (j := .exec r) (.inr (.underBind r f)))

def pushed (F K : Family I 0) : Family I 0 :=
  fun a c => ∃ f k, F a f ∧ K a k ∧ ∀ y, More (c ◃ y) (f ◃ y ◃ newCell ◃ k)

inductive Kont (B : Locations I) : List Expr → Family I 0 → Prop where
  | nil : Kont B [] (exactTerm done)
  | cons {g gs F T} : Layout B g F → Kont B gs T → Kont B (g::gs) (pushed F T)

theorem Kont.mono {B C : Locations I} {T} (h : Kont B fs T)
    (ext : ∀ {r i U}, B r i U → C r i U) : Kont C fs T := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons (t.mono ext) ih

theorem Kont.flexible {h : History A P r n j H} (t : Kont h.refs fs K) : Flexible j K := by
  induction t with
  | nil => exact fun _ t _ => t
  | cons t _ ih =>
    rintro a W V f g k e ⟨x,y,u,v,s⟩ c
    exact ⟨x,y,t.flexible e u c,ih e v c,s⟩

theorem call_bind {F : Family I 0} {T : Family I 0} {a g t}
    (f : F a g) (k : T a t) (u : Expr) :
    ∃ c, pushed F T a c ∧ Head (WithFix.erase bindAction ◃ u ◃ g ◃ newCell ◃ t) (u ◃ newCell ◃ c) := by
  obtain ⟨c,s,w⟩ := bind_action u g t
  exact ⟨c,⟨g,t,f,k,w⟩,s⟩

namespace History
variable (h : History A P r n j H)

theorem grows (l : n ≤ m) {s i U} (e : Retired h.refs n m s i U) : (h.grow l).refs s i U := by
  rcases e with (a | ⟨a,b,c⟩) | ⟨a,b,c⟩
  · exact .inl a
  · exact .inr ⟨a,Nat.lt_of_lt_of_le b l,c⟩
  · exact .inr ⟨Nat.le_trans h.active a,b,c⟩

def Doing (X K : Family (Index I) 0) :=
  h.AtAction K fun a k code => ∃ y, X a y ∧ code = y ◃ newCell ◃ k

def Giving (X K : Family (Index I) 0) :=
  ∀ {a W f d}, h.ready a j W f d → give j H.1 h.last K X a W f d

def Handed (w : Expr) :=
  ∃ fs x X K, w = stack fs (ret x) ∧ Layout h.refs x X ∧ Kont h.refs fs K ∧ h.Giving X K

theorem Doing.change {h : History A P r n j H} (s : h.Doing X K)
    {L : Family (Index I) 0} {action}
    (run : ∀ {a y z}, X a y → K a z → ∃ u v, L a u ∧ action a u v ∧
      Head (y ◃ newCell ◃ z) v) : h.AtAction L action := by
  intro a W f d p
  obtain ⟨b,z,_,pos,addr,tab,t,⟨y,x,rfl⟩,u,v,w,e⟩ := s p
  obtain ⟨c,q,l,m,g⟩ := run x t
  exact ⟨b,c,q,pos,addr,tab,l,m,u,v,w,e.trans (arg (arg (arg g _) _) _)⟩

theorem Doing.next {h : History A P r n j H} (s : h.Doing X K) (l : n ≤ m)
    {Y} (reach : Leads X Y) : (h.grow l).Doing Y K := by
  refine s.change (L := K) (action := fun a k code => ∃ y, Y a y ∧ code = y ◃ newCell ◃ k) ?_
  intro a y z u v
  obtain ⟨w,t,e⟩ := reach u
  exact ⟨z,_,v,⟨w,e,rfl⟩,arg (arg t _) _⟩

theorem initial (t : Layout A x P) :
    ∃ X, Layout (History.empty A P r).refs x X ∧
      (History.empty A P r).Doing X (exactTerm done) := by
  obtain ⟨X,u,v⟩ := t.enter (r := r) (n := r+1) (j := 1)
    (J := fun _ => 0) (birth := fun _ => 0)
    (ready := (History.empty A P r).ready) (held := (History.empty A P r).held)
  refine ⟨X,u,?_⟩
  rintro a W f d ⟨rfl,rfl,y,nil,p,b,rfl⟩
  exact ⟨trivial,done,_,_,_,_,rfl,⟨y,v p,rfl⟩,numeral_succ numeral_zero,numeral_zero,b,.refl⟩

end History
end Languages.SystemF.WithST.NoStrict.Replay
