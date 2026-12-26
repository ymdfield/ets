import Languages.Counter.System

namespace Languages.Counter
open ETS

private theorem singleton {a b : Nat} (le : b ≤ a) : Valid ⟨[a],[(0,b)]⟩ := by
  rintro x y ⟨i, h, rfl⟩
  cases h with
  | head => exact le
  | tail _ h => cases h

abbrev Reset.extension : Extension := ⟨[4], [(0,0)]⟩
def Reset := [Reset.extension]

abbrev Pause.extension : Extension := ⟨[2], [(0,2)]⟩
def Pause := Reset ⊞ [Pause.extension]

abbrev WithPause := counter (Pause ⊞ Reset)

theorem WithPause.guarantees : Progress WithPause ∧ Preservation WithPause :=
  certify [⟨Reset.extension, singleton (Nat.zero_le 4)⟩, ⟨Pause.extension, singleton (Nat.le_refl 2)⟩]
theorem WithPause.progress : Progress WithPause := guarantees.1
theorem WithPause.preservation : Preservation WithPause := guarantees.2
theorem WithPause.soundness : Soundness WithPause := soundness_of _ progress preservation

/-- Use the root step `4 → 0` as `5 → 1` under a frame. -/
theorem resetUnder : WithPause.dyn.Step () 5 1 :=
  .under (i := ()) () (.root (.inr ⟨Reset.extension, .head _, 0, .head _, rfl⟩))

abbrev Increment : Extension := ⟨[0], [(0,1)]⟩
abbrev Overflow := counter [Increment]

theorem overflow : ¬ Preservation Overflow := by
  intro h
  have step : Overflow.dyn.Step () 0 1 :=
    .root (.inr ⟨Increment, .head _, 0, .head _, rfl⟩)
  have bad := h () 0 1 0 (bounded.mpr (Nat.le_refl 0)) step
  exact Nat.not_succ_le_zero 0 (bounded.mp bad)

end Languages.Counter
