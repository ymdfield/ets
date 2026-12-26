import ExtensibleTypeSystem.Core.IndexedContainer

namespace ETS.IC
variable {I : Type}

def empty (I : Type) : IC I where
  Shape _ := Empty
  Pos s := nomatch s
  next s := nomatch s

/-- A rule without premises. Its `Shape` is the evidence at each index. -/
def facts (P : I → Prop) : IC I where
  Shape i := PLift (P i)
  Pos _ := Empty
  next _ p := nomatch p

theorem derives_facts {P : I → Prop} {i} : Derives (facts P) i ↔ P i := by
  constructor
  · rintro ⟨s, _⟩
    exact s.down
  · exact fun h => .apply ⟨h⟩ (fun p => nomatch p)

/-- The position type and the index at each position. The position type may vary with the rule
arguments. -/
abbrev Positions (I : Type) := Σ P : Type, P → I

def Positions.append (a b : Positions I) : Positions I :=
  ⟨a.1 ⊕ b.1, Sum.elim a.2 b.2⟩

def positions (xs : List I) : Positions I := ⟨Fin xs.length, xs.get⟩

/-- Choose a rule argument. Later argument types and the number of premises may depend on this
choice. -/
def collect {A : Type} (f : A → IC I) : IC I where
  Shape i := Σ a, (f a).Shape i
  Pos s := (f s.1).Pos s.2
  next s := (f s.1).next s.2

def inferEach (ps : Positions I) (j : I) : IC I where
  Shape i := PLift (j = i)
  Pos _ := ps.1
  next _ := ps.2

def inferFrom (ps : List I) (j : I) := inferEach (positions ps) j

/-- Map the conclusion and all premises by the same map. Take `Derives` after adding rules. -/
def map {J : Type} (f : I → J) (R : IC I) : IC J where
  Shape j := Σ i, {_s : R.Shape i // f i = j}
  Pos s := R.Pos s.2.val
  next s p := f (R.next s.2.val p)

/-- Children on both sides refer to the same composed inductive type. -/
def sum (A B : IC I) : IC I where
  Shape i := A.Shape i ⊕ B.Shape i
  Pos
    | .inl s => A.Pos s
    | .inr s => B.Pos s
  next
    | .inl s => A.next s
    | .inr s => B.next s

end ETS.IC

namespace ETS
/-- A sequence of children. In the binary case `true` selects the left and `false` the right.
Types may vary by position. -/
scoped notation "⟪" x ", " y "⟫" => (fun i => match i with | true => x | false => y)
scoped notation "⟪" x "⟫" => (fun (_ : Unit) => x)
scoped notation "⟪⟫" => (fun (i : Empty) => Empty.elim i)

scoped infixr:30 " ─── " => IC.inferFrom
scoped infixr:27 " ⊕ᵢ " => IC.sum
scoped macro "⋃ᵢ " x:ident " : " α:term ", " f:term : term =>
  `(IC.collect (fun $x : $α => $f))
end ETS
