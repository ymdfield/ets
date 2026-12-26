import ExtensibleTypeSystem.Core.IndexedContainer

/-!
多種類の変数を持つ構文。`Γ s` は種類 `s` の変数の数で、`Fin (Γ s)` の
小さい添字から外側の変数を並べる。各子位置の束縛数 `k` は種類ごとに異なり、
既存の変数は `Fin.castAdd`、新たに束縛された変数は `Fin.natAdd` で参照する。
型付け判断はこのライブラリに含めない。
-/
namespace ETS.Binding

/-- 環境 `Γ` の末尾に束縛を一つ追加する。既存の変数の番号は変わらない。 -/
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

/-- 引数列の等式から束縛数と各位置の引数の一致を取り出す。 -/
theorem ofFn_inj {α : Type u} {n m : Nat} {xs : Fin n → α} {ys : Fin m → α}
    (e : List.ofFn xs = List.ofFn ys) : n = m ∧ HEq xs ys := by
  have h := congrArg List.length e
  simp only [List.length_ofFn] at h
  cases h
  refine ⟨rfl,heq_of_eq (funext fun i => ?_)⟩
  have l : i.val < (List.ofFn xs).length := by simp
  have r : i.val < (List.ofFn ys).length := by simp
  exact (List.getElem_ofFn l).symm.trans ((List.getElem_of_eq e l).trans (List.getElem_ofFn r))

/-- 束縛数が一つのとき、複数束縛用の環境拡張を `snoc` で表す。 -/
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

/-- 変数での処理と、束縛を越える際の環境の更新を指定する構造再帰。 -/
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

/-- 変数の子位置は空なので、その子を与える関数の相違を帰納法の利用者に露出させない。 -/
theorem induction {P : ∀ {u γ}, Term b u γ → Prop}
    (variableCase : ∀ {u γ} (i : Fin (γ u)), P (var b (Γ := γ) (s := u) i))
    (nodeCase : ∀ {u γ} (a : C.Shape u)
      (ts : ∀ p, Term b (C.next a p) (extend γ (b a p))),
      (∀ p, P (ts p)) → P (node b (Γ := γ) a ts))
    {s : S} {Γ : S → Nat} (t : Term b s Γ) : P t := by
  refine Tree.rec (R := scopedIC b) (motive := fun i t => P (u := i.1) (γ := i.2) t) ?_ t
  intro i a ts ih
  cases a with
  | inl x =>
    have eq : ts = (fun p => Empty.elim p) := funext fun p => nomatch p
    rw [eq]
    exact variableCase x
  | inr a => exact nodeCase a ts ih

@[simp] theorem rename_var (ρ : Ren Γ Δ) (i : Fin (Γ s)) :
    rename b ρ (var b (s := s) i) = var b (s := s) (ρ s i) := rfl

@[simp] theorem subst_var (σ : Sub b Γ Δ) (i : Fin (Γ s)) :
    subst b σ (var b (s := s) i) = σ s i := rfl

theorem rename_node (ρ : Ren Γ Δ) (a : C.Shape s) (ts) :
    rename b ρ (node b a ts) =
      node b a (fun p => rename b (liftRen ρ (b a p)) (ts p)) := rfl

theorem subst_node (σ : Sub b Γ Δ) (a : C.Shape s) (ts) :
    subst b σ (node b a ts) =
      node b a (fun p => subst b (liftSub b σ (b a p)) (ts p)) := rfl

@[simp] theorem rename_id (t : Term b s Γ) : rename b (fun _ i => i) t = t := by
  induction t using induction b with
  | variableCase => rfl
  | @nodeCase s Γ a ts ih =>
    rw [rename_node]
    apply congrArg (node b a)
    funext p
    have eq : liftRen (Γ := Γ) (Δ := Γ) (fun _ i => i) (b a p) = fun _ i => i := by
      funext u i
      cases i using Fin.addCases <;> simp only [liftRen, Fin.addCases_left, Fin.addCases_right]
    rw [eq, ih]

@[simp] theorem subst_id (t : Term b s Γ) : subst b (fun _ i => var b i) t = t := by
  induction t using induction b with
  | variableCase => rfl
  | @nodeCase s Γ a ts ih =>
    rw [subst_node]
    apply congrArg (node b a)
    funext p
    have eq : liftSub b (Γ := Γ) (Δ := Γ) (fun _ i => var b i) (b a p) = fun _ i => var b i := by
      funext u i
      cases i using Fin.addCases <;>
        simp only [liftSub, Fin.addCases_left, Fin.addCases_right, weaken, rename_var]
    rw [eq, ih]

theorem rename_rename (ρ : Ren Γ Δ) (τ : Ren Δ Θ) (t : Term b s Γ) :
    rename b τ (rename b ρ t) = rename b (fun u i => τ u (ρ u i)) t := by
  induction t using induction b generalizing Δ Θ with
  | variableCase => rfl
  | nodeCase a ts ih =>
    simp only [rename_node, ih]
    apply congrArg (node b a)
    funext p
    apply congrArg (fun r => rename b r (ts p))
    funext u i
    cases i using Fin.addCases <;> simp only [liftRen, Fin.addCases_left, Fin.addCases_right]

theorem subst_rename (ρ : Ren Γ Δ) (σ : Sub b Δ Θ) (t : Term b s Γ) :
    subst b σ (rename b ρ t) = subst b (fun u i => σ u (ρ u i)) t := by
  induction t using induction b generalizing Δ Θ with
  | variableCase => rfl
  | nodeCase a ts ih =>
    simp only [rename_node, subst_node, ih]
    apply congrArg (node b a)
    funext p
    apply congrArg (fun r => subst b r (ts p))
    funext u i
    cases i using Fin.addCases <;>
      simp only [liftRen, liftSub, Fin.addCases_left, Fin.addCases_right]

theorem rename_subst (σ : Sub b Γ Δ) (ρ : Ren Δ Θ) (t : Term b s Γ) :
    rename b ρ (subst b σ t) = subst b (fun u i => rename b ρ (σ u i)) t := by
  induction t using induction b generalizing Δ Θ with
  | variableCase => rfl
  | nodeCase a ts ih =>
    simp only [rename_node, subst_node, ih]
    apply congrArg (node b a)
    funext p
    apply congrArg (fun r => subst b r (ts p))
    funext u i
    cases i using Fin.addCases <;>
      simp only [liftSub, Fin.addCases_left, Fin.addCases_right, weaken, rename_var,
        rename_rename, liftRen]

theorem subst_subst (σ : Sub b Γ Δ) (τ : Sub b Δ Θ) (t : Term b s Γ) :
    subst b τ (subst b σ t) = subst b (fun u i => subst b τ (σ u i)) t := by
  induction t using induction b generalizing Δ Θ with
  | variableCase => rfl
  | nodeCase a ts ih =>
    simp only [subst_node, ih]
    apply congrArg (node b a)
    funext p
    apply congrArg (fun r => subst b r (ts p))
    funext u i
    cases i using Fin.addCases <;>
      simp only [liftSub, Fin.addCases_left, Fin.addCases_right, weaken, subst_var,
        subst_rename, rename_subst]

end ETS.Binding
