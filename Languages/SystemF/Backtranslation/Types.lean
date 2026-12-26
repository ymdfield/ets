import Languages.SystemF.LocalState.Operations

/-! Type back-translation from §6.2. Besides read and write operations, `Ref` holds the address
compared by `eqSTRef` as a Church numeral. The region variable of `runST` becomes the
continuation result type. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding
local notation "ι" => Signature.extendRight ST.ops
local notation "Σ₀" => (SystemF.ops ⊕ₛ source)
local notation "Σ₁" => (SystemF.ops ⊕ₛ Fix.ops)
local infixr:65 " ⇒ₜ " => arr
variable {n k : Nat}

def number (n : Nat) : Ty Fix.ops n :=
  let r := tvar (E := Fix.ops) (Fin.last n)
  all ((r ⇒ₜ r) ⇒ₜ r ⇒ₜ r)

/-- `∀r. (Nat → ((b → d) → d) → (b → d → d) → r) → r` -/
def ref : Ty Fix.ops 2 :=
  let d := tvar (E := Fix.ops) (n := 3) 0
  let b := tvar (E := Fix.ops) (n := 3) 1
  let r := tvar (E := Fix.ops) (n := 3) 2
  all ((number 3 ⇒ₜ ((b ⇒ₜ d) ⇒ₜ d) ⇒ₜ (b ⇒ₜ d ⇒ₜ d) ⇒ₜ r) ⇒ₜ r)

def binary (F : Ty Fix.ops 2) (d b : Ty Fix.ops n) :=
  substTy (snoc (snoc Fin.elim0 d) b) F

def alloc : Ty Fix.ops 1 :=
  let d := tvar (E := Fix.ops) (n := 2) 0
  let b := tvar (E := Fix.ops) (n := 2) 1
  all (b ⇒ₜ (ref ⇒ₜ d) ⇒ₜ d)

def act : Ty Fix.ops 2 :=
  let d := tvar (E := Fix.ops) (n := 2) 0
  let b := tvar (E := Fix.ops) (n := 2) 1
  substTy (fun _ => d) alloc ⇒ₜ (b ⇒ₜ d) ⇒ₜ d

def boolean : Ty Fix.ops 0 := all (tvar 0 ⇒ₜ tvar 0 ⇒ₜ tvar 0)

private def Output : Sigma (TwoLevel.scopes Unit).Scope → Type
  | ⟨.ty,u⟩ => Ty Fix.ops (u ())
  | ⟨.tm,_⟩ => Unit

private def lower : ∀ {i}, Tree Σ₀.container i → Output i
  | ⟨.tm,_⟩, _ => ()
  | ⟨.ty,_⟩, .node (.inl ⟨(),i⟩) _ => tvar i
  | ⟨.ty,_⟩, .node (.inr (.inl .arr)) c => arr (lower (c true)) (lower (c false))
  | ⟨.ty,_⟩, .node (.inr (.inl .all)) c => all (lower (c ()))
  | ⟨.ty,_⟩, .node (.inr (.inr (.inr .unitTy))) _ => substTy Fin.elim0 WithFix.U
  | ⟨.ty,_⟩, .node (.inr (.inr (.inr .boolTy))) _ => substTy Fin.elim0 boolean
  | ⟨.ty,_⟩, .node (.inr (.inr (.inr .st))) c => binary act (lower (c true)) (lower (c false))
  | ⟨.ty,_⟩, .node (.inr (.inr (.inr .stref))) c => binary ref (lower (c true)) (lower (c false))
termination_by structural _ t => t

def backTy (A : Ty source n) : Ty Fix.ops n := lower A

theorem backTy_arr (A B : Ty source n) : backTy (arr A B) = arr (backTy A) (backTy B) := rfl
theorem backTy_all (A : Ty source (n+1)) : backTy (all A) = all (backTy A) := rfl
theorem backTy_var (i : Fin n) : backTy (tvar i) = tvar i := rfl

private theorem inductionTy {P : ∀ {n}, Ty source n → Prop}
    (v : ∀ {n} (i : Fin n), P (tvar i))
    (a : ∀ {n} (A B : Ty source n), P A → P B → P (arr A B))
    (q : ∀ {n} (A : Ty source (n+1)), P A → P (all A))
    (u : ∀ {n}, P (n := n) ST.unitTy) (b : ∀ {n}, P (n := n) ST.boolTy)
    (s : ∀ {n} (A B : Ty source n), P A → P B → P (ST.st A B))
    (r : ∀ {n} (A B : Ty source n), P A → P B → P (ST.stref A B))
    (A : Ty source n) : P A := by
  let Q : ∀ {i}, Tree Σ₀.container i → Prop
    | ⟨.ty,γ⟩, e => ∀ {k : Nat} (h : γ = fun _ => k),
      P (Eq.rec (motive := fun δ _ => TwoLevel.Ty Σ₀ δ) e h)
    | ⟨.tm,_⟩, _ => True
  suffices ∀ {i} (x : Tree Σ₀.container i), Q x from this A rfl
  intro i A
  induction A with
  | @node i op c ih =>
    obtain ⟨cat,γ⟩ := i
    cases cat
    · intro k h
      subst γ
      change P (n := k) (Tree.node op c)
      rcases op with ⟨⟨⟩,i⟩ | a' | f | p
      · have eq : c = (fun j => Empty.elim j) := by funext j; cases j
        rw [eq]; exact v i
      · cases a' with
        | arr =>
          have eq : (Tree.node (.inr (.inl .arr)) c : Ty source k) = arr (c true) (c false) := by
            apply congrArg (Tree.node _); funext j; cases j <;> rfl
          rw [eq]; exact a _ _ (ih true rfl) (ih false rfl)
        | all =>
          have eq : (Tree.node (.inr (.inl .all)) c : Ty source k) = all (c ()) := by
            apply congrArg (Tree.node _); funext j; cases j; rfl
          rw [eq]; exact q _ (ih () rfl)
      · cases f
      · cases p
        case unitTy =>
          have eq : c = ⟪⟫ := by funext j; cases j
          rw [eq]; exact u
        case boolTy =>
          have eq : c = ⟪⟫ := by funext j; cases j
          rw [eq]; exact b
        case st =>
          have eq : (Tree.node (.inr (.inr (.inr .st))) c : Ty source k) = ST.st (c true) (c false) := by
            apply congrArg (Tree.node _); funext j; cases j <;> rfl
          rw [eq]; exact s _ _ (ih true rfl) (ih false rfl)
        case stref =>
          have eq : (Tree.node (.inr (.inr (.inr .stref))) c : Ty source k) = ST.stref (c true) (c false) := by
            apply congrArg (Tree.node _); funext j; cases j <;> rfl
          rw [eq]; exact r _ _ (ih true rfl) (ih false rfl)
    · trivial

theorem backTy_embed (A : Ty Fix.ops n) : backTy (ι A) = A := by
  let Q : ∀ {i}, Tree Σ₁.container i → Prop
    | ⟨.ty,γ⟩, e => ∀ {k : Nat} (h : γ = fun _ => k),
      let a := Eq.rec (motive := fun δ _ => TwoLevel.Ty Σ₁ δ) e h
      backTy (ι a) = a
    | ⟨.tm,_⟩, _ => True
  suffices ∀ {i} (x : Tree Σ₁.container i), Q x from this A rfl
  intro i x
  induction x with
  | @node i op c ih =>
    obtain ⟨cat,γ⟩ := i
    cases cat
    · intro k h; subst γ
      rcases op with ⟨⟨⟩,j⟩ | a | f
      · apply congrArg (Tree.node _); funext j; cases j
      · cases a with
        | arr =>
          change arr (backTy (ι (c true))) (backTy (ι (c false))) = _
          rw [ih true rfl,ih false rfl]
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        | all =>
          change all (backTy (ι (c ()))) = _
          rw [ih () rfl]
          apply congrArg (Tree.node _); funext j; cases j; rfl
      · cases f
    · trivial

theorem backTy_st (s A : Ty source n) : backTy (ST.st s A) = binary act (backTy s) (backTy A) := rfl
theorem backTy_ref (s A : Ty source n) : backTy (ST.stref s A) = binary ref (backTy s) (backTy A) := rfl
theorem backTy_unit : backTy (ST.unitTy (n := n)) = substTy Fin.elim0 WithFix.U := rfl
theorem backTy_bool : backTy (ST.boolTy (n := n)) = substTy Fin.elim0 boolean := rfl

theorem sub_binary (σ : Fin n → Ty Fix.ops k) (F : Ty Fix.ops 2) (a b : Ty Fix.ops n) :
    substTy σ (binary F a b) = binary F (substTy σ a) (substTy σ b) := by
  unfold binary
  rw [WithFix.parts.subst_subst]
  congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => obtain rfl : j = 0 := Subsingleton.elim _ _; rfl

private theorem ren_binary (ρ : Fin n → Fin k) (F : Ty Fix.ops 2) (a b : Ty Fix.ops n) :
    renameTy ρ (binary F a b) = binary F (renameTy ρ a) (renameTy ρ b) := by
  unfold binary
  rw [WithFix.parts.rename_subst]
  congr 1
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => obtain rfl : j = 0 := Subsingleton.elim _ _; rfl

theorem backTy_rename (ρ : Fin n → Fin k) (A : Ty source n) :
    backTy (renameTy ρ A) = renameTy ρ (backTy A) := by
  suffices ∀ {k} (ρ : Fin n → Fin k), backTy (renameTy ρ A) = renameTy ρ (backTy A) from this ρ
  refine inductionTy (P := fun {n} A => ∀ {k} (ρ : Fin n → Fin k),
    backTy (renameTy ρ A) = renameTy ρ (backTy A)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  · intros; rfl
  · intro _ a b ha hb _ ρ
    rw [publicParts.rename_arr,backTy_arr,backTy_arr,WithFix.parts.rename_arr,ha,hb]
  · intro _ a ha _ ρ
    rw [publicParts.rename_all,backTy_all,backTy_all,WithFix.parts.rename_all,ha]
  · intro _ _ ρ
    have e : renameTy ρ (ST.unitTy (E := source)) = ST.unitTy := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [e,backTy_unit,backTy_unit,WithFix.parts.rename_subst]
    congr 1; funext i; exact Fin.elim0 i
  · intro _ _ ρ
    have e : renameTy ρ (ST.boolTy (E := source)) = ST.boolTy := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [e,backTy_bool,backTy_bool,WithFix.parts.rename_subst]
    congr 1; funext i; exact Fin.elim0 i
  · intro n s a hs ha k ρ
    have e : renameTy ρ (ST.st s a) = ST.st (renameTy ρ s) (renameTy ρ a) := by
      apply congrArg (Tree.node _); funext j; cases j <;> exact congrArg (fun g =>
        TwoLevel.rename Σ₀ (s := .ty) (γ := fun _ => n) (δ := fun _ => k) g _)
        (TwoLevel.lift_zero (fun _ => ρ))
    rw [e,backTy_st,backTy_st,ren_binary,hs,ha]
  · intro n s a hs ha k ρ
    have e : renameTy ρ (ST.stref s a) = ST.stref (renameTy ρ s) (renameTy ρ a) := by
      apply congrArg (Tree.node _); funext j; cases j <;> exact congrArg (fun g =>
        TwoLevel.rename Σ₀ (s := .ty) (γ := fun _ => n) (δ := fun _ => k) g _)
        (TwoLevel.lift_zero (fun _ => ρ))
    rw [e,backTy_ref,backTy_ref,ren_binary,hs,ha]

theorem backTy_subst (σ : Fin n → Ty source k) (A : Ty source n) :
    backTy (substTy σ A) = substTy (backTy ∘ σ) (backTy A) := by
  suffices ∀ {k} (σ : Fin n → Ty source k),
      backTy (substTy σ A) = substTy (backTy ∘ σ) (backTy A) from this σ
  refine inductionTy (P := fun {n} A => ∀ {k} (σ : Fin n → Ty source k),
    backTy (substTy σ A) = substTy (backTy ∘ σ) (backTy A)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  · intros; rfl
  · intro _ a b ha hb _ σ
    rw [publicParts.subst_arr,backTy_arr,backTy_arr,WithFix.parts.subst_arr,ha,hb]
  · intro _ a ha _ σ
    have eq : backTy ∘ publicParts.liftSub σ = WithFix.parts.liftSub (backTy ∘ σ) := by
      funext i; cases i using Fin.lastCases <;>
        simp only [Parts.liftSub,addCases_one,Function.comp_apply,snoc_last,snoc_castSucc,
          backTy_rename,backTy_var]
    rw [publicParts.subst_all,backTy_all,backTy_all,WithFix.parts.subst_all,ha,eq]
  · intro _ _ σ
    rw [Public.subUnit,backTy_unit,backTy_unit,WithFix.parts.subst_subst]
    congr 1; funext i; exact Fin.elim0 i
  · intro _ _ σ
    have e : substTy σ (ST.boolTy (E := source)) = ST.boolTy := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [e,backTy_bool,backTy_bool,WithFix.parts.subst_subst]
    congr 1; funext i; exact Fin.elim0 i
  · intro _ s a hs ha _ σ
    rw [Public.subST,backTy_st,backTy_st,sub_binary,hs,ha]
  · intro _ s a hs ha _ σ
    rw [Public.subRef,backTy_ref,backTy_ref,sub_binary,hs,ha]

end Languages.SystemF.WithST.NoStrict
