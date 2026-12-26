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

def rules {R : Type} (describe : R → I × Positions I) : IC I where
  Shape i := {r : R // (describe r).1 = i}
  Pos s := (describe s.val).2.1
  next s := (describe s.val).2.2

theorem derives_rules {R : Type} (d : R → I × Positions I) (i : I) :
    Derives (rules d) i ↔
      ∃ r, (d r).1 = i ∧ ∀ p, Derives (rules d) ((d r).2.2 p) := by
  constructor
  · rintro ⟨⟨r, h⟩, ps⟩
    exact ⟨r, h, ps⟩
  · rintro ⟨r, h, ps⟩
    exact .apply ⟨r, h⟩ ps

/-- Children on both sides refer to the same composed inductive type. -/
def sum (A B : IC I) : IC I where
  Shape i := A.Shape i ⊕ B.Shape i
  Pos
    | .inl s => A.Pos s
    | .inr s => B.Pos s
  next
    | .inl s => A.next s
    | .inr s => B.next s

/-- Injection paths for bases using sums. Constructor definitions need not fix the order of
composition. -/
class inductive Path (A : IC I) : IC I → Type 1 where
  | here : Path A A
  | left {B C : IC I} : Path A B → Path A (B.sum C)
  | right {B C : IC I} : Path A C → Path A (B.sum C)

def Path.node {A B : IC I} (p : Path A B) {i : I} (s : A.Shape i)
    (ts : ∀ q, Tree B (A.next s q)) : Tree B i :=
  go p fun t cs => .node t cs
where
  go {C : IC I} (path : Path A C)
      (put : ∀ t : C.Shape i, (∀ q, Tree B (C.next t q)) → Tree B i) : Tree B i :=
    match path with
    | .here => put s ts
    | .left q => go q fun t => put (.inl t)
    | .right q => go q fun t => put (.inr t)

variable {A B C : IC I} {R : I → I → Type}

/-- `R i j` maps scopes within a category. Interpret just one layer of each syntax fragment,
receiving recursive calls only for children of the composed tree. -/
abbrev Layer (A B : IC I) (R : I → I → Type) :=
  ∀ {i} (s : A.Shape i),
    (∀ p, ∀ {k}, R (A.next s p) k → Tree B k) → ∀ {j}, R i j → Tree B j

def Layer.empty : Layer (IC.empty I) B R :=
  fun {_} s => nomatch s

def Layer.rules {D : Type} (d : D → I × Positions I)
    (act : ∀ a : D, (∀ p, ∀ {k}, R ((d a).2.2 p) k → Tree B k) →
      ∀ {j}, R (d a).1 j → Tree B j) : Layer (IC.rules d) B R := by
  rintro i ⟨a, h⟩
  subst i
  exact act a

def Layer.sum (l : Layer A C R) (r : Layer B C R) : Layer (A.sum B) C R
  | _, .inl s => l s
  | _, .inr s => r s

def Layer.run (act : Layer A A R) {i j} (ρ : R i j) (t : Tree A i) : Tree A j :=
  match t with
  | .node s cs => act s (fun p {_} r => Layer.run act r (cs p)) ρ
termination_by structural t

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
