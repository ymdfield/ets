import Languages.SystemF.System

/-! Target of System F type erasure. Retain only term binders and restrict evaluation contexts to
function position. APIs extending ordinary evaluation choose syntax `E` and threaded
evaluation state `S`. -/
namespace Languages.SystemF.Untyped
open ETS ETS.Binding

inductive Op : TwoLevel.Cat → Type where
  | lam : Op .tm
  | app : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .lam => ⟨Unit, fun _ => .term (fun _ => 0) 1⟩
    | .app => ⟨Bool, fun _ => .term (fun _ => 0) 0⟩

abbrev Term (E : Syntax) (m : Nat) := TwoLevel.Tm (ops ⊕ₛ E) (fun _ => 0) m
variable {E : Syntax} {m k : Nat}

def var (i : Fin m) : Term E m := TwoLevel.var _ i
def lam (e : Term E (m+1)) : Term E m := (ops ⊕ₛ E).node (.inl .lam) ⟪e⟫
def app (f x : Term E m) : Term E m := (ops ⊕ₛ E).node (.inl .app) ⟪f,x⟫
def rename (g : Fin m → Fin k) (e : Term E m) : Term E k :=
  TwoLevel.rename _ (γ := (fun _ => 0,m)) ((fun _ => id),g) e
def subst (σ : Fin m → Term E k) (e : Term E m) : Term E k :=
  TwoLevel.subst _ (γ := (fun _ => 0,m)) (TwoLevel.tvar _,σ) e

def liftSub (l : Nat) (σ : Fin m → Term E k) : Fin (m+l) → Term E (k+l) :=
  Fin.addCases (fun i => rename (Fin.castAdd l) (σ i)) (fun i => var (Fin.natAdd k i))

theorem liftSub_zero (σ : Fin m → Term E k) : liftSub 0 σ = σ := by
  unfold liftSub
  rw [TwoLevel.addCases_zero]
  exact funext fun i => TwoLevel.rename_id (ops ⊕ₛ E) (σ i)

theorem subst_rename {q} (g : Fin m → Fin k) (σ : Fin k → Term E q) (x : Term E m) :
    subst σ (rename g x) = subst (σ ∘ g) x :=
  TwoLevel.subst_rename (ops ⊕ₛ E) (s := .tm) (γ := (fun _ => 0,m)) (δ := (fun _ => 0,k))
    (θ := (fun _ => 0,q)) ((fun _ => id),g) (TwoLevel.tvar _,σ) x

theorem subst_subst {q} (σ : Fin m → Term E k) (τ : Fin k → Term E q) (x : Term E m) :
    subst τ (subst σ x) = subst (subst τ ∘ σ) x :=
  TwoLevel.subst_subst (ops ⊕ₛ E) (s := .tm) (γ := (fun _ => 0,m)) (δ := (fun _ => 0,k))
    (θ := (fun _ => 0,q)) (TwoLevel.tvar _,σ) (TwoLevel.tvar _,τ) x

theorem subst_lam (σ : Fin m → Term E k) (b : Term E (m+1)) :
    subst σ (lam b) = lam (subst (liftSub 1 σ) b) := by
  unfold subst lam TwoLevel.subst
  erw [Signature.Action.run_node]
  apply congrArg (Tree.node _)
  funext i
  have eq : (TwoLevel.sub (ops ⊕ₛ E)).lift (γ := (fun _ => 0,m)) (δ := (fun _ => 0,k))
      (.term (fun _ => 0) 1) (TwoLevel.tvar _,σ) = (TwoLevel.tvar _,liftSub 1 σ) :=
    Prod.ext (TwoLevel.up_zero _ _) rfl
  erw [eq]; rfl

/-- Call-by-name β-reduction. Closing free variables before substituting the argument gives the
same term as first replacing the last variable of the open body. -/
theorem close_beta (δ : Fin m → Term E 0) (b : Term E (m+1)) (x : Term E m) :
    subst (fun _ => subst δ x) (subst (liftSub 1 δ) b) = subst δ (subst (snoc var x) b) := by
  rw [subst_subst,subst_subst]
  apply congrArg (fun σ => subst σ b)
  funext i
  cases i using Fin.lastCases with
  | last => simp only [Function.comp_apply,liftSub,addCases_one,snoc_last]; rfl
  | cast j =>
    simp only [Function.comp_apply,liftSub,addCases_one,snoc_castSucc,subst_rename]
    refine Eq.trans ?_ (TwoLevel.subst_id (ops ⊕ₛ E) (δ j))
    exact congrArg (fun σ : Fin 0 → Term E 0 => subst σ (δ j)) (funext fun i => nomatch i)

/-- Use preservation of the term relation under binders twice from the same induction. First
rename both sides to the same variable, then substitute arbitrary related terms. -/
def Parallel (R : ∀ {m}, Term E m → Term E m → Prop) :=
  ∀ (P : ∀ {m k}, (Fin m → Term E k) → (Fin m → Term E k) → Prop),
    (∀ {m k} {σ τ : Fin m → Term E k}, P σ τ → ∀ i, R (σ i) (τ i)) →
    (∀ {m k} {σ τ : Fin m → Term E k}, P σ τ → P (liftSub 1 σ) (liftSub 1 τ)) →
    ∀ {m k} {x y : Term E m} {σ τ : Fin m → Term E k}, R x y → P σ τ → R (subst σ x) (subst τ y)

variable {R : ∀ {m}, Term E m → Term E m → Prop} {x y : Term E m}

theorem Parallel.rename (p : Parallel R) (v : ∀ {m} (i : Fin m), R (var i) (var i))
    (h : R x y) (ρ : Fin m → Fin k) :
    R (Untyped.rename ρ x) (Untyped.rename ρ y) := by
  have eq (a : Term E m) : Untyped.rename ρ a = subst (var ∘ ρ) a :=
    (TwoLevel.subst_id (ops ⊕ₛ E) (Untyped.rename ρ a)).symm.trans (subst_rename ρ var a)
  rw [eq,eq]
  refine p (fun {_ _} σ τ => ∀ i, ∃ j, σ i = var j ∧ τ i = var j) ?_ ?_ h (fun i => ⟨ρ i,rfl,rfl⟩)
  · intro _ _ σ τ s i
    obtain ⟨j,a,b⟩ := s i; rw [a,b]
    exact v j
  · intro _ _ σ τ s i
    cases i using Fin.lastCases with
    | last => simp only [liftSub,addCases_one,snoc_last]; exact ⟨_,rfl,rfl⟩
    | cast i =>
      obtain ⟨j,a,b⟩ := s i
      simp only [liftSub,addCases_one,snoc_castSucc,a,b]
      exact ⟨j.castSucc,rfl,rfl⟩

theorem Parallel.substitute (p : Parallel R) (v : ∀ {m} (i : Fin m), R (var i) (var i))
    {σ τ : Fin m → Term E k} (h : R x y) (s : ∀ i, R (σ i) (τ i)) :
    R (subst σ x) (subst τ y) := by
  refine p (fun {_ _} σ τ => ∀ i, R (σ i) (τ i)) (fun t => t) ?_ h s
  intro _ _ σ τ t i
  cases i using Fin.lastCases with
  | last => simp only [liftSub,addCases_one,snoc_last]; exact v _
  | cast i =>
    simp only [liftSub,addCases_one,snoc_castSucc]
    exact p.rename v (t i) _

abbrev Config (E : Syntax) (S : Type) (_ : Unit) := S × Term E 0
abbrev Component (E : Syntax) (S J : Type) := Fragment J (Config E S)

inductive Root {S : Type} : S × Term E 0 → S × Term E 0 → Prop where
  | beta (s b x) : Root (s,app (lam b) x) (s,subst (fun _ => x) b)

def host (E : Syntax) {S J : Type} : Component E S J where
  rules := IC.empty _
  values _ := IC.facts fun x => ∃ b, x.2.2 = lam b
  Frame _ _ _ _ := Term E 0
  fill := fun _ _ {_ _} x z => (z.1,app z.2 x)
  root _ _ _ _ _ := Root
end Languages.SystemF.Untyped
