import ExtensibleTypeSystem.Core
import ExtensibleTypeSystem.Libraries.Container

/-!
Embed the evaluation judgments referenced by each declaration into the composed sum. Lean
checks that each component preserves configuration types. Transport frames and root rules
along these equalities. Map final-form premises by the same map as their conclusions. Take the
inductive closure just once, after composition.
-/
namespace ETS

section
variable {M N : Type} {C : M → Type} {D : N → Type}
    (f : M → N) (same : ∀ i, C i = D (f i))

def mapFinal (a : IC (Sigma C)) : IC (Sigma D) :=
  a.map fun x => ⟨f x.1, cast (same x.1) x.2⟩

def restrictFinal (p : ∀ j, D j → Prop) : ∀ i, C i → Prop :=
  fun i x => p (f i) (cast (same i) x)

inductive MapFrame (F : M → M → Type) : N → N → Type where
  | embed {i j} : F i j → MapFrame F (f i) (f j)

def mapFill {F : M → M → Type} (fill : ∀ {i j}, F i j → C i → C j) :
    ∀ {i j}, MapFrame f F i j → D i → D j
  | _, _, .embed a, x => cast (same _) (fill a (cast (same _).symm x))

def restrictFill {F : N → N → Type} (fill : ∀ {i j}, F i j → D i → D j) :
    ∀ {i j}, F (f i) (f j) → C i → C j :=
  fun {_ _} a x => cast (same _).symm (fill a (cast (same _) x))

inductive MapRoot (r : ∀ i, C i → C i → Prop) : ∀ j, D j → D j → Prop where
  | embed {i x y} : r i x y → MapRoot r (f i) (cast (same i) x) (cast (same i) y)

/-- A root rule sees the forbidden single-frame action and the endpoints and action of the entire
context. Other APIs may introduce intermediate evaluation judgments. -/
abbrev Segments (C : M → Type) :=
  (∀ i, (C i → C i) → Prop) → ∀ i j, (C i → C j) → Prop

variable {F : N → N → Type} (act : ∀ {i j}, F i j → D i → D j)

def avoids (blocked : (Σ i j, D i → D j) → Prop) : ∀ {i j}, Ctx F i j → Prop
  | _, _, .hole => True
  | _, j, .wrap (j := a) frame k => ¬blocked ⟨a,j,act frame⟩ ∧ avoids blocked k

/-- `ban` identifies frames returning to the same evaluation judgment by extensional equality of
actions. Require a context that agrees with `plug` on every hole filling. -/
def segments (f : M → N) (eq : ∀ i, C i = D (f i)) : Segments C :=
  fun ban i o k => ∃ ctx : Ctx F (f i) (f o),
    avoids (D := D) act (fun frame => ∃ j a, ban j a ∧
      frame = ⟨f j,f j,fun y => cast (eq j) (a (cast (eq j).symm y))⟩) ctx ∧
    ∀ x, plug (C := D) (Frame := F) act ctx (cast (eq i) x) = cast (eq o) (k x)
end

def sumFill {M : Type} {C : M → Type} {F G : M → M → Type}
    (left : ∀ {i j}, F i j → C i → C j) (right : ∀ {i j}, G i j → C i → C j) :
    ∀ {i j}, F i j ⊕ G i j → C i → C j :=
  fun {_ _} => Sum.elim left right

/-- One component before composition. Final forms refer to static derivations in the full system,
frames additionally to final forms, and root rules additionally to all frames. -/
structure Fragment {M : Type} (J : Type) (C : M → Type) where
  rules : IC J
  values : (J → Prop) → IC (Sigma C)
  Frame : (J → Prop) → (∀ i, C i → Prop) → M → M → Type
  fill : ∀ h v {i j}, Frame h v i j → C i → C j
  root : (J → Prop) → (∀ i, C i → Prop) →
    ∀ (F : M → M → Type), (∀ {i j}, F i j → C i → C j) → ∀ i, C i → C i → Prop

namespace Fragment
variable {J M N : Type} {C : M → Type} {D : N → Type}

def empty : Fragment J C where
  rules := IC.empty _
  values _ := IC.empty _
  Frame _ _ _ _ := Empty
  fill := fun _ _ {_ _} f => nomatch f
  root _ _ _ _ _ _ _ := False

def sum (a b : Fragment J C) : Fragment J C where
  rules := a.rules ⊕ᵢ b.rules
  values h := a.values h ⊕ᵢ b.values h
  Frame h v i j := a.Frame h v i j ⊕ b.Frame h v i j
  fill h v := sumFill (C := C) (a.fill h v) (b.fill h v)
  root h v F act i x y := a.root h v F act i x y ∨ b.root h v F act i x y

/-- Transport local judgments to the full system. Intermediate judgments in a segment need not lie
in the image of `f`. -/
def embed (f : M → N) (same : ∀ i, C i = D (f i))
    (rules : IC J) (values : (J → Prop) → IC (Sigma C))
    (frame : (J → Prop) → (∀ i, C i → Prop) → M → M → Type)
    (fill : ∀ h v {i j}, frame h v i j → C i → C j)
    (root : (J → Prop) → (∀ i, C i → Prop) →
      ∀ (F : M → M → Type), (∀ {i j}, F i j → C i → C j) → Segments C →
        ∀ i, C i → C i → Prop) : Fragment J D where
  rules := rules
  values h := mapFinal f same (values h)
  Frame h v := MapFrame f (frame h (restrictFinal f same v))
  fill h v := mapFill f same (fill h (restrictFinal f same v))
  root h v F act := MapRoot f same
    (root h (restrictFinal f same v) (fun i j => F (f i) (f j))
      (restrictFill (F := F) f same act) (segments (F := F) act f same))

def language (a : Fragment J C) {T : M → Type}
    (start : M) (typing : ∀ i, C i → T i → J) : Language :=
  let h := Derives a.rules
  let v := fun i x => Derives (a.values h) ⟨i,x⟩
  { Judgment := J
    staticRules := a.rules
    dyn := {
      Mode := M
      Config := C
      Frame := a.Frame h v
      fill := a.fill h v
      finalRules := a.values h
      root := a.root h v (a.Frame h v) (a.fill h v) }
    Spec := T
    typingJudgment := typing
    start := start }
end Fragment

scoped infixr:27 " ⊕ₗ " => Fragment.sum

/-- Observe both endpoints of a root reduction via the decomposition in `Dynamics.step_iff`.
Relate the endpoints of the contextual step and accumulate observations. `record` does not
determine whether the step is enabled. -/
def Dynamics.traces {A : Type} (D : Dynamics)
    (record : ∀ i, D.Config i → D.Config i → A → A)
    (j : D.Mode) (start : D.Config j) (initial : A) : IC (D.Config j × A) :=
  ([] ─── (start,initial)) ⊕ᵢ
  (⋃ᵢ i : D.Mode, ⋃ᵢ E : Ctx D.Frame i j, ⋃ᵢ x : D.Config i, ⋃ᵢ y : D.Config i,
    ⋃ᵢ _step : PLift (D.root i x y), ⋃ᵢ a : A,
      let fillCtx := plug (Frame := D.Frame) (C := D.Config) D.fill E
      [(fillCtx x,a)] ─── (fillCtx y,record i x y a))

namespace Dynamics
variable {D : Dynamics} {i j : D.Mode} {x y z : D.Config i}

def Converges (D : Dynamics) (i : D.Mode) (x : D.Config i) :=
  ∃ y, D.Steps i x y ∧ D.Final i y

theorem Steps.trans (h : D.Steps i x y) (k : D.Steps i y z) : D.Steps i x z := by
  induction h with
  | refl => exact k
  | cons s _ ih => exact .cons s (ih k)

theorem Steps.under (f : D.Frame i j) (h : D.Steps i x y) :
    D.Steps j (D.fill f x) (D.fill f y) := by
  induction h with
  | refl => exact .refl
  | cons s _ ih => exact .cons (.under f s) ih

theorem Converges.progress (h : D.Converges i x) : D.CanProgress i x := by
  obtain ⟨_,s,v⟩ := h
  cases s with
  | refl => exact .inl v
  | cons a _ => exact .inr ⟨_,a⟩

/-- A converging configuration admits induction over every nonempty reduction prefix.
The caller chooses the first step, which need not come from the convergence witness. -/
theorem Converges.induct {P : D.Config i → Prop}
    (unique : ∀ {a b c}, D.Step i a b → D.Step i a c → b = c)
    (stop : ∀ {a b}, D.Final i a → D.Step i a b → False)
    (next : ∀ x, D.Converges i x →
      (∀ {first}, D.Step i x first → ∀ {last}, D.Steps i first last → P last) → P x)
    (h : D.Converges i x) : P x := by
  obtain ⟨y,s,v⟩ := h
  suffices ∀ z, D.Steps i x z → P z from this x .refl
  induction s with
  | refl =>
    rintro _ (_ | ⟨a,_⟩)
    · exact next _ ⟨_,.refl,v⟩ fun a => (stop v a).elim
    · exact (stop v a).elim
  | cons a s ih =>
    have tail := ih v
    rintro _ (_ | ⟨b,r⟩)
    · apply next _ ⟨_,.cons a s,v⟩
      intro _ b _ r
      cases unique a b
      exact tail _ r
    · cases unique a b; exact tail _ r

theorem Steps.converges_iff
    (unique : ∀ {a b c}, D.Step i a b → D.Step i a c → b = c)
    (stop : ∀ {a b}, D.Final i a → D.Step i a b → False)
    (h : D.Steps i x y) : D.Converges i x ↔ D.Converges i y := by
  constructor
  · induction h with
    | refl => exact id
    | cons s _ ih =>
      rintro ⟨z,t,v⟩
      cases t with
      | refl => exact False.elim (stop v s)
      | cons u us => cases unique s u; exact ih ⟨_,us,v⟩
  · rintro ⟨z,t,v⟩
    exact ⟨z,h.trans t,v⟩

/-- Distinguish a well-typed example of divergence from a final form under deterministic
evaluation. -/
def Cycles (D : Dynamics) (i : D.Mode) (x : D.Config i) :=
  ∃ y, D.Step i x y ∧ D.Steps i y x

theorem Cycles.under (f : D.Frame i j) (h : D.Cycles i x) : D.Cycles j (D.fill f x) := by
  obtain ⟨_,s,t⟩ := h
  exact ⟨_,.under f s,t.under f⟩

theorem Cycles.diverges
    (unique : ∀ {a b c}, D.Step i a b → D.Step i a c → b = c)
    (stop : ∀ {a b}, D.Final i a → D.Step i a b → False)
    (h : D.Cycles i x) : ¬ D.Converges i x := by
  intro c
  refine Converges.induct (P := fun x => ¬ D.Cycles i x) unique stop ?_ c h
  intro x _ ih loop
  obtain ⟨_,s,k⟩ := loop
  exact ih s k ⟨_,s,k⟩

variable (D : Dynamics) {A : Type} (record : ∀ i, D.Config i → D.Config i → A → A)

/-- An observation trace shared by a step inside a context and the enclosing step. -/
inductive Tick : ∀ i, D.Config i → A → D.Config i → A → Prop where
  | root {i x y a} : D.root i x y → Tick i x a y (record i x y a)
  | under {i j x a y b} (f : D.Frame i j) :
      Tick i x a y b → Tick j (D.fill f x) a (D.fill f y) b

/-- Decompose a reduction sequence with root observations from the front. At length 0 both
configurations and traces coincide. -/
inductive Segment (i : D.Mode) : Nat → D.Config i → A → D.Config i → A → Prop where
  | nil {x a} : Segment i 0 x a x a
  | cons {x a y b z c n} : D.Tick record i x a y b → Segment i n y b z c →
      Segment i (n+1) x a z c

variable {D record} {i : D.Mode} {x y z : D.Config i} {a b c : A} {n : Nat}

theorem Tick.step (h : D.Tick record i x a y b) : D.Step i x y := by
  induction h with
  | root r => exact .root r
  | under f _ ih => exact .under f ih

theorem Segment.steps (s : D.Segment record i n x a y b) : D.Steps i x y := by
  induction s with
  | nil => exact .refl
  | cons t _ ih => exact .cons t.step ih

theorem Segment.zero (h : D.Segment record i 0 x a y b) : x = y ∧ a = b := by
  cases h
  exact ⟨rfl,rfl⟩

theorem Segment.uncons (h : D.Segment record i (n+1) x a z c) :
    ∃ y b, D.Tick record i x a y b ∧ D.Segment record i n y b z c := by
  cases h with
  | cons t u => exact ⟨_,_,t,u⟩

theorem Segment.under {j : D.Mode} (f : D.Frame i j) (h : D.Segment record i n x a y b) :
    D.Segment record j n (D.fill f x) a (D.fill f y) b := by
  induction h with
  | nil => exact .nil
  | cons t _ ih => exact .cons (.under f t) ih

theorem Segment.context {j : D.Mode} (E : Ctx D.Frame i j) (s : D.Segment record i n x a y b) :
    D.Segment record j n (plug (Frame := D.Frame) (C := D.Config) D.fill E x) a
      (plug (Frame := D.Frame) (C := D.Config) D.fill E y) b := by
  induction E with
  | hole => exact s
  | wrap f _ ih => exact ih.under f

theorem Tick.context {j : D.Mode} (E : Ctx D.Frame i j) (r : D.root i x y) :
    D.Tick record j (plug (Frame := D.Frame) (C := D.Config) D.fill E x) a
      (plug (Frame := D.Frame) (C := D.Config) D.fill E y) (record i x y a) := by
  induction E with
  | hole => exact .root r
  | wrap f _ ih => exact .under f ih

end Dynamics
end ETS
