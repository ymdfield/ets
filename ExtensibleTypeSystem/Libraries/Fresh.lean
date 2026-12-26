/-! A partial bijection between two executions that issue identifiers in order of creation. -/
namespace ETS.Fresh

abbrev Names := Nat → Nat → Prop
variable {W : Names} {n m : Nat}

def Valid (W : Names) (n m : Nat) :=
  (∀ ⦃r t⦄, W r t → r < n ∧ t < m) ∧
  ∀ ⦃r t s u⦄, W r t → W s u → (r = s ↔ t = u)

def Extends (W V : Names) := ∀ ⦃r t⦄, W r t → V r t

def empty : Names := fun _ _ => False
theorem valid_empty : Valid empty n m :=
  ⟨fun _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩

theorem fresh (ok : Valid W n m) :
    ∃ V, Extends W V ∧ Valid V (n+1) (m+1) ∧ V n m := by
  refine ⟨fun r t => W r t ∨ (r = n ∧ t = m),fun _ _ h => .inl h,⟨?_,?_⟩,.inr ⟨rfl,rfl⟩⟩
  · rintro r t (h | ⟨rfl,rfl⟩)
    · have := ok.1 h; omega
    · omega
  · rintro r t s u (h | ⟨rfl,rfl⟩) (g | ⟨rfl,rfl⟩)
    · exact ok.2 h g
    · have := ok.1 h; omega
    · have := ok.1 g; omega
    · simp

end ETS.Fresh
