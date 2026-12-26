import Languages.Counter.System

namespace Languages.Counter
open ETS

abbrev Reset.extension : Extension := ⟨[4], [(0,0)]⟩
def Reset := [Reset.extension]

theorem Reset.valid : Valid Reset.extension := by
  rintro x y ⟨i, h, _⟩
  cases h with
  | head => exact Nat.zero_le _
  | tail _ h => cases h

abbrev Pause.extension : Extension := ⟨[2], [(0,2)]⟩
def Pause := Reset ⊞ [Pause.extension]

theorem Pause.valid : Valid Pause.extension := by
  rintro x y ⟨i, h, rfl⟩
  cases h with
  | head => exact Nat.le_refl _
  | tail _ h => cases h

abbrev WithPause := counter (Pause ⊞ Reset)

theorem WithPause.guarantees : Progress WithPause ∧ Preservation WithPause :=
  certify [⟨_, Reset.valid⟩, ⟨_, Pause.valid⟩]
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
