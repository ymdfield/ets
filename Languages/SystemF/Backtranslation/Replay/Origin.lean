/-! Occurrence provenance from §8.2. Paths list only read positions, newest first. The history
table uniquely determines the preceding store position. `Origin J i p t` gives a path from
allocation position `i` to just before `t`. -/
namespace Languages.SystemF.WithST.NoStrict.Replay

inductive Origin (J : Nat → Nat) (i : Nat) : List Nat → Nat → Prop where
  | fresh {t} : i < t → Origin J i [] t
  | read {p r t} : Origin J i p (J r) → J r < r → r < t → Origin J i (r :: p) t

namespace Origin
variable {J : Nat → Nat} {i r j t : Nat} {p : List Nat}

theorem after (h : Origin J i p t) : i < t := by
  induction h with
  | fresh lt => exact lt
  | read _ a b prev => omega

theorem later (h : Origin J i p j) (le : j ≤ t) : Origin J i p t := by
  cases h with
  | fresh lt => exact .fresh (by omega)
  | read a b c => exact .read a b (by omega)

theorem stable {K : Nat → Nat} (h : Origin J i p t) (eq : ∀ r, r < t → J r = K r) :
    Origin K i p t := by
  induction h with
  | fresh lt => exact .fresh lt
  | @read p r t _ a b ih =>
    apply Origin.read _ _ b
    · rw [← eq r b]
      exact ih (fun k l => eq k (by omega))
    · rw [← eq r b]; exact a

/-- If there is a next read to jump to, the current position has not passed its source store. -/
inductive Route (J : Nat → Nat) (t : Nat) : Nat → List Nat → Prop where
  | finish {j : Nat} : j ≤ t → Route J t j []
  | jump {j r : Nat} {rs : List Nat} : j ≤ J r → J r < r → Route J t (r+1) rs → Route J t j (r :: rs)

theorem Route.bound (h : Route J t j p) : j ≤ t := by
  induction h with
  | finish le => exact le
  | jump _ _ _ ih => omega

theorem Route.terminal (h : Route J t t p) : p = [] := by
  cases h with
  | finish => rfl
  | jump _ _ f => have := f.bound; omega

private theorem Route.prepend {rs} (h : Route J t j p) (k : Route J r t rs) :
    Route J r j (p ++ rs) := by
  induction h with
  | finish l =>
    cases k with
    | finish e => exact .finish (Nat.le_trans l e)
    | jump e a b => exact .jump (Nat.le_trans l e) a b
  | jump a b _ ih => exact .jump a b ih

theorem route (h : Origin J i p t) : Route J t (i+1) p.reverse := by
  induction h with
  | fresh lt => exact .finish lt
  | read _ a b ih =>
    rw [List.reverse_cons]
    exact ih.prepend (.jump (Nat.le_refl _) a (.finish b))

/-- Advance one operation at a time until the designated store, then jump to its corresponding
read. -/
theorem Route.next (h : Route J t j p) (lt : j < t) :
    Route J t (j+1) p ∨
      ∃ r rs, p = r :: rs ∧ J r = j ∧ j < r ∧ r < t ∧ Route J t (r+1) rs := by
  cases h with
  | finish => exact .inl (.finish lt)
  | @jump _ r rs l a b =>
    rcases Nat.eq_or_lt_of_le l with e | u
    · exact .inr ⟨r,rs,rfl,e.symm,by omega,b.bound,b⟩
    · exact .inl (.jump u a b)

/-- `A(x), A(y), W(x,y), R(x), W(y), R(y)`. The path to target 5 passes through read 4. -/
example {J : Nat → Nat} (readX : J 4 = 3) :
    Origin J 2 [4] 5 ∧ Route J 5 3 [4] := by
  have h : Origin J 2 [4] 5 := .read (.fresh (by omega)) (by omega) (by decide)
  exact ⟨h,h.route⟩

end Origin
end Languages.SystemF.WithST.NoStrict.Replay
