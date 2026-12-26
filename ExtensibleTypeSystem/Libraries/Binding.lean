import ExtensibleTypeSystem.Core.IndexedContainer

/-!
Syntax with multiple sorts of variables. `Γ s` counts variables of sort `s`; smaller indices
in `Fin (Γ s)` denote outer variables. At each child position the binder count `k` varies by
sort. Use `Fin.castAdd` for existing variables and `Fin.natAdd` for newly bound ones. This
library does not include typing judgments.
-/
namespace ETS.Binding

/-- Append one binding to environment `Γ` without renumbering existing variables. -/
def snoc {α : Sort u} {n : Nat} (Γ : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.lastCases (motive := fun _ => α) a Γ

@[simp] theorem snoc_castSucc {α : Sort u} {n : Nat} (Γ : Fin n → α) (a : α) (i : Fin n) :
    snoc Γ a i.castSucc = Γ i :=
  Fin.lastCases_castSucc (motive := fun _ => α) i

@[simp] theorem snoc_last {α : Sort u} {n : Nat} (Γ : Fin n → α) (a : α) :
    snoc Γ a (Fin.last n) = a :=
  Fin.lastCases_last (motive := fun _ => α)

theorem ofFn_snoc {α : Type u} {n : Nat} (xs : Fin n → α) (x : α) :
    List.ofFn (snoc xs x) = List.ofFn xs ++ [x] := by
  rw [List.ofFn_succ_last]; simp only [snoc_castSucc,snoc_last]

/-- Extract equality of binder counts and of arguments at each position from equality of argument
sequences. -/
theorem ofFn_inj {α : Type u} {n m : Nat} {xs : Fin n → α} {ys : Fin m → α}
    (e : List.ofFn xs = List.ofFn ys) : n = m ∧ HEq xs ys := by
  have h := congrArg List.length e
  simp only [List.length_ofFn] at h
  cases h
  refine ⟨rfl,heq_of_eq (funext fun i => ?_)⟩
  have l : i.val < (List.ofFn xs).length := by simp
  have r : i.val < (List.ofFn ys).length := by simp
  exact (List.getElem_ofFn l).symm.trans ((List.getElem_of_eq e l).trans (List.getElem_ofFn r))

/-- Express multiple-binding environment extension by `snoc` for a single binder. -/
theorem addCases_one {α : Sort u} {n : Nat} (f : Fin n → α) (g : Fin 1 → α) :
    Fin.addCases (motive := fun _ => α) f g = snoc f (g 0) := by
  funext i
  cases i using Fin.addCases with
  | left i => exact (Fin.addCases_left i).trans (snoc_castSucc f (g 0) i).symm
  | right j =>
    have : j = 0 := Subsingleton.elim _ _
    subst j
    rw [Fin.addCases_right]
    exact (snoc_last f (g 0)).symm

variable {S : Type} {C : IC S}

abbrev Binders (C : IC S) :=
  ∀ {s : S} (a : C.Shape s), C.Pos a → S → Nat

abbrev extend (Γ k : S → Nat) := fun s => Γ s + k s

variable (b : Binders C)

def scopedIC : IC (S × (S → Nat)) where
  Shape i := Fin (i.2 i.1) ⊕ C.Shape i.1
  Pos
    | .inl _ => Empty
    | .inr a => C.Pos a
  next := fun {i} a => match a with
    | .inl _ => Empty.elim
    | .inr a => fun p => (C.next a p, extend i.2 (b a p))

abbrev Term (s : S) (Γ : S → Nat) := Tree (scopedIC b) (s, Γ)
abbrev Ren (Γ Δ : S → Nat) := ∀ s, Fin (Γ s) → Fin (Δ s)
abbrev Sub (Γ Δ : S → Nat) := ∀ s, Fin (Γ s) → Term b s Δ

variable {Γ Δ Θ : S → Nat} {s : S}

def var (i : Fin (Γ s)) : Term b s Γ :=
  .node (.inl i) (fun p => p.elim)

def node (a : C.Shape s) (ts : ∀ p, Term b (C.next a p) (extend Γ (b a p))) :
    Term b s Γ := .node (.inr a) ts

def liftRen (ρ : Ren Γ Δ) (k : S → Nat) : Ren (extend Γ k) (extend Δ k) :=
  fun t => Fin.addCases (fun i => Fin.castAdd (k t) (ρ t i)) (Fin.natAdd (Δ t))

/-- Structural recursion parameterized by the variable case and the environment update when
crossing binders. -/
private def traverse {E : (S → Nat) → (S → Nat) → Type}
    (act : ∀ {γ δ}, E γ δ → Sub b γ δ)
    (up : ∀ {γ δ}, E γ δ → ∀ k, E (extend γ k) (extend δ k))
    {i} {δ : S → Nat} (e : E i.2 δ) (t : Tree (scopedIC b) i) : Term b i.1 δ :=
  match t with
  | .node (.inl x) _ => act e i.1 x
  | .node (.inr a) ts => node b a fun p =>
      traverse (E := E) act up (up e (b a p)) (ts p)
termination_by structural t

def rename (ρ : Ren Γ Δ) (t : Term b s Γ) : Term b s Δ :=
  traverse b (E := Ren) (fun r _ i => var b (r _ i)) liftRen ρ t

def weaken (k : S → Nat) (t : Term b s Γ) : Term b s (extend Γ k) :=
  rename b (fun u => Fin.castAdd (k u)) t

def liftSub (σ : Sub b Γ Δ) (k : S → Nat) : Sub b (extend Γ k) (extend Δ k) :=
  fun t => Fin.addCases (fun i => weaken b k (σ t i)) (fun j => var b (Fin.natAdd (Δ t) j))

def subst (σ : Sub b Γ Δ) (t : Term b s Γ) : Term b s Δ :=
  traverse b (E := Sub b) (fun σ => σ) (liftSub b) σ t

end ETS.Binding
