import ExtensibleTypeSystem.Core.IndexedContainer

namespace ETS

section Contexts
variable {M : Type}

/-- The first index is the evaluation judgment of the hole, the second that of the entire context.
Root rules can also use this definition. -/
inductive Ctx (Frame : M → M → Type) : M → M → Type where
  | hole {i} : Ctx Frame i i
  | wrap {i j k} : Frame j k → Ctx Frame i j → Ctx Frame i k

def plug {C : M → Type} {Frame : M → M → Type}
    (fill : ∀ {i j}, Frame i j → C i → C j)
    {i j} (E : Ctx Frame i j) (c : C i) : C j :=
  match E with
  | .hole => c
  | .wrap f rest => fill f (plug (Frame := Frame) (C := C) fill rest c)
end Contexts

/-- `fill` acts on the whole configuration, including state. Root rules relate configurations of
the same evaluation judgment. -/
structure Dynamics where
  Mode : Type
  Config : Mode → Type
  Frame : Mode → Mode → Type
  fill : ∀ {i j}, Frame i j → Config i → Config j
  finalRules : IC (Sigma Config)
  root : ∀ i, Config i → Config i → Prop

namespace Dynamics
variable (D : Dynamics)

def Final (i : D.Mode) (c : D.Config i) : Prop :=
  Derives D.finalRules ⟨i, c⟩

inductive Step : ∀ i, D.Config i → D.Config i → Prop where
  | root {i c d} : D.root i c d → Step i c d
  | under {i j c d} (f : D.Frame i j) :
      Step i c d → Step j (D.fill f c) (D.fill f d)

inductive Steps (i : D.Mode) : D.Config i → D.Config i → Prop where
  | refl {c} : Steps i c c
  | cons {c d e} : D.Step i c d → Steps i d e → Steps i c e

def CanProgress (i : D.Mode) (c : D.Config i) : Prop :=
  D.Final i c ∨ ∃ d, D.Step i c d

/-- Equivalence between inductive closure under frames and enclosing both sides of a root
reduction in the same evaluation context. -/
theorem step_iff {j} {c d : D.Config j} :
    D.Step j c d ↔ ∃ (i : D.Mode) (E : Ctx D.Frame i j) (x y : D.Config i),
      D.root i x y ∧ c = plug (Frame := D.Frame) (C := D.Config) D.fill E x ∧
        d = plug (Frame := D.Frame) (C := D.Config) D.fill E y := by
  constructor
  · intro h
    induction h with
    | root r => exact ⟨_, .hole, _, _, r, rfl, rfl⟩
    | under f _ ih =>
      obtain ⟨i, E, x, y, r, rfl, rfl⟩ := ih
      exact ⟨_, .wrap f E, x, y, r, rfl, rfl⟩
  · rintro ⟨i, E, x, y, r, rfl, rfl⟩
    induction E with
    | hole => exact .root r
    | wrap f _ ih => exact .under f ih

end Dynamics
end ETS
