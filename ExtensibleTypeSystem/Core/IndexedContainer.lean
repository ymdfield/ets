namespace ETS

/-- `Shape` gives one layer at each index, `Pos` the child positions, and `next` each child's
index. -/
structure IC (I : Type) where
  Shape : I → Type
  Pos : {i : I} → Shape i → Type
  next : {i : I} → (s : Shape i) → Pos s → I

/-- Fix one layer, then fill the recursive positions with trees. -/
inductive Tree {I : Type} (R : IC I) : I → Type where
  | node {i} (s : R.Shape i)
      (child : ∀ p : R.Pos s, Tree R (R.next s p)) : Tree R i

/-- Choose a rule with conclusion `i` and derive all its premises. -/
inductive Derives {I : Type} (R : IC I) : I → Prop where
  | apply {i} (s : R.Shape i)
      (prem : ∀ p : R.Pos s, Derives R (R.next s p)) : Derives R i

end ETS
