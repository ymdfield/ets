namespace ETS

/-- `Shape` は添字ごとの一段の構造、`Pos` は子の位置、`next` は子の添字。 -/
structure IC (I : Type) where
  Shape : I → Type
  Pos : {i : I} → Shape i → Type
  next : {i : I} → (s : Shape i) → Pos s → I

/-- 一段の構造を固定してから再帰位置を木で埋める。 -/
inductive Tree {I : Type} (R : IC I) : I → Type where
  | node {i} (s : R.Shape i)
      (child : ∀ p : R.Pos s, Tree R (R.next s p)) : Tree R i

/-- 結論 `i` を持つ規則を一つ選び、その全前提を導出する。 -/
inductive Derives {I : Type} (R : IC I) : I → Prop where
  | apply {i} (s : R.Shape i)
      (prem : ∀ p : R.Pos s, Derives R (R.next s p)) : Derives R i

end ETS
