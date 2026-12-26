import ExtensibleTypeSystem

/-!
A bounded counter. `n : b` means `n ≤ b`. A base step decrements a positive counter by one. A
frame adds one to both sides. An API selects one of the exposed starting values and adds a
step from it to a specified value.
-/
namespace Languages.Counter
open ETS

abbrev Signature := List Nat
abbrev Semantics (s : Signature) := List (Fin s.length × Nat)
abbrev Extension := Sigma Semantics

/-- Include dependencies first, admitting each pair of signature and transition table only once. -/
def combine (xs ys : List Extension) := (xs ++ ys).eraseDups
scoped infixl:65 " ⊞ " => combine

def Jump (m : Extension) (x y : Nat) : Prop :=
  ∃ i, (i, y) ∈ m.2 ∧ m.1.get i = x

def Valid (m : Extension) : Prop := ∀ x y, Jump m x y → y ≤ x

def finished : IC (Sigma (fun _ : Unit => Nat)) := [] ─── ⟨(), 0⟩

abbrev dynamics (ms : List Extension) : Dynamics where
  Mode := Unit
  Config _ := Nat
  Frame _ _ := Unit
  fill _ n := n + 1
  finalRules := finished
  root _ x y := x = y + 1 ∨ ∃ m ∈ ms, Jump m x y

abbrev counter (ms : List Extension) : Language where
  Judgment := Nat × Nat
  staticRules := IC.facts fun (n, b) => n ≤ b
  dyn := dynamics ms
  Spec _ := Nat
  typingJudgment _ n b := (n, b)
  start := ()

theorem bounded {ms : List Extension} {i : Unit} {n b : Nat} :
    OK (counter ms) i n b ↔ n ≤ b :=
  IC.derives_facts (I := Nat × Nat) (P := fun (x, y) => x ≤ y) (i := (n, b))

private theorem valid_of_mem {m : Extension} {ms : List {m // Valid m}}
    (member : m ∈ ms.map Subtype.val) : Valid m := by
  induction ms with
  | nil => cases member
  | cons v _ ih =>
    cases member with
    | head => exact v.property
    | tail _ h => exact ih h

theorem decreases (ms : List {m // Valid m}) {i x y}
    (step : (dynamics (ms.map Subtype.val)).Step i x y) : y ≤ x := by
  induction step with
  | root h =>
    rcases h with h | ⟨m, member, jump⟩
    · rw [h]; exact Nat.le_succ _
    · exact valid_of_mem member _ _ jump
  | under _ _ ih => exact Nat.succ_le_succ ih

theorem certify (ms : List {m // Valid m}) :
    Progress (counter (ms.map Subtype.val)) ∧ Preservation (counter (ms.map Subtype.val)) := by
  constructor
  · intro n _ _
    change Nat at n
    cases n with
    | zero =>
      left
      exact .apply ⟨rfl⟩ (fun p => nomatch p)
    | succ n => exact .inr ⟨n, .root (.inl rfl)⟩
  · intro i n m b ht step
    exact bounded.mpr (Nat.le_trans (decreases ms step) (bounded.mp ht))

end Languages.Counter
