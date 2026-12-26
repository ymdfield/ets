import ExtensibleTypeSystem.Core.Language

namespace ETS
variable (L : Language)

def ProgressAt (i : L.dyn.Mode) : Prop :=
  ∀ c a, OK L i c a → L.dyn.CanProgress i c

def PreservationAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a, OK L i c a → L.dyn.Step i c d → OK L i d a

def SoundnessAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a, OK L i c a → L.dyn.Steps i c d →
    OK L i d a ∧ L.dyn.CanProgress i d

def Progress : Prop := ProgressAt L L.start
def Preservation : Prop := ∀ i, PreservationAt L i
def Soundness : Prop := SoundnessAt L L.start

theorem soundness_iff (i : L.dyn.Mode) :
    SoundnessAt L i ↔ ProgressAt L i ∧ PreservationAt L i := by
  constructor
  · intro safe
    constructor
    · intro c a h
      exact (safe c c a h .refl).2
    · intro c d a h step
      exact (safe c d a h (.cons step .refl)).1
  · rintro ⟨prog, pres⟩ c d a h steps
    induction steps with
    | refl => exact ⟨h, prog _ _ h⟩
    | cons step _ ih => exact ih (pres _ _ _ h step)

/-- Specialize preservation for all judgments to the initial judgment. -/
theorem soundness_of (prog : Progress L) (pres : Preservation L) :
    Soundness L :=
  (soundness_iff L L.start).mpr ⟨prog, pres L.start⟩

end ETS
