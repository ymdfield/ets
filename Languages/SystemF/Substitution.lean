import Languages.SystemF.System

/-!
`Has` mixes base and API rules. Transport type and term variables simultaneously. Under type
abstractions weaken term variable images with respect to type variables too. For the
conclusion type of type application, use the six laws for composed syntax to commute universal
instantiation with environment operations.
-/
namespace Languages.SystemF
open ETS
open ETS.Binding (snoc snoc_castSucc snoc_last addCases_one)

structure Parts where
  E : Syntax
  extra : Component E

namespace Parts
variable (S : Parts)

abbrev rules := (host S.E).rules ⊕ᵢ S.extra.rules

variable {n m p : Nat} {Γ : Env S.E n m} {e x : Tm S.E n m} {A B : Ty S.E n}

abbrev Has (Γ : Env S.E n m) (e : Tm S.E n m) (A : Ty S.E n) :=
  Derives S.rules (.has Γ e A)

abbrev weaken (Γ : Env S.E n m) : Env S.E (n + 1) m :=
  fun i => renameTy Fin.castSucc (Γ i)

abbrev inst (C : Ty S.E (n + 1)) (B : Ty S.E n) :=
  substTy (snoc tvar B) C

theorem varTy (Γ : Env S.E n m) (i : Fin m) : S.Has Γ (var i) (Γ i) :=
  .apply (.inl ⟨.varTy n m Γ i, ⟨rfl⟩⟩) (fun p => nomatch p)

theorem lamTy {b} (h : S.Has (snoc Γ A) b B) : S.Has Γ (lam A b) (arr A B) :=
  .apply (.inl ⟨.lamTy n m Γ A b B, ⟨rfl⟩⟩) (by
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h)

theorem appTy (f : S.Has Γ e (arr A B)) (u : S.Has Γ x A) : S.Has Γ (app e x) B := by
  refine .apply (.inl ⟨.appTy n m Γ e x A B, ⟨rfl⟩⟩) ?_
  intro i
  change Fin 2 at i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl
  · exact f
  · exact u

theorem tabsTy {b C} (h : S.Has (S.weaken Γ) b C) : S.Has Γ (tabs b) (all C) :=
  .apply (.inl ⟨.tabsTy n m Γ b C, ⟨rfl⟩⟩) (by
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h)

theorem tappTy {C} (h : S.Has Γ e (all C)) (B : Ty S.E n) :
    S.Has Γ (tapp e B) (S.inst C B) :=
  .apply (.inl ⟨.tappTy n m Γ e B C, ⟨rfl⟩⟩) (by
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h)

abbrev Cases (P : ∀ {n m}, Env S.E n m → Tm S.E n m → Ty S.E n → Prop) :=
  IC.Cases S.rules S.extra.rules (fun j => match j with | .has Δ t T => P Δ t T)

theorem induct {P : ∀ {n m}, Env S.E n m → Tm S.E n m → Ty S.E n → Prop}
    (ext : S.Cases P)
    (v : ∀ {n m} (Γ : Env S.E n m) i, P Γ (var i) (Γ i))
    (l : ∀ {n m} (Γ : Env S.E n m) A b B, P (snoc Γ A) b B → P Γ (lam A b) (arr A B))
    (a : ∀ {n m} (Γ : Env S.E n m) f x A B, S.Has Γ x A → P Γ f (arr A B) → P Γ x A → P Γ (app f x) B)
    (tl : ∀ {n m} (Γ : Env S.E n m) b C, P (S.weaken Γ) b C → P Γ (tabs b) (all C))
    (ta : ∀ {n m} (Γ : Env S.E n m) e B C, P Γ e (all C) → P Γ (tapp e B) (S.inst C B))
    (h : S.Has Γ e A) : P Γ e A := by
  refine IC.Cases.derive (P := fun j => match j with | .has Δ t T => P Δ t T) (IC.Cases.sum ?_ ext) h
  rintro _ ⟨r, eq⟩ ps ih
  cases r <;> obtain ⟨rfl⟩ := eq
  case varTy => exact v _ _
  case lamTy => exact l _ _ _ _ (ih (0 : Fin 1))
  case appTy => exact a _ _ _ _ _ (ps (1 : Fin 2)) (ih (0 : Fin 2)) (ih (1 : Fin 2))
  case tabsTy => exact tl _ _ _ (ih (0 : Fin 1))
  case tappTy => exact ta _ _ _ _ (ih (0 : Fin 1))

private theorem rename_id (A : Ty S.E n) : renameTy id A = A := Binding.TwoLevel.rename_id _ A
theorem subst_id (A : Ty S.E n) : substTy tvar A = A := Binding.TwoLevel.subst_id _ A
theorem rename_rename {q} (f : Fin n → Fin p) (g : Fin p → Fin q) (A : Ty S.E n) :
    renameTy g (renameTy f A) = renameTy (fun i => g (f i)) A :=
  Binding.TwoLevel.rename_rename _ (s := .ty) (γ := fun _ => n) (δ := fun _ => p) (θ := fun _ => q) (fun _ => f) (fun _ => g) A
theorem subst_rename {q} (f : Fin n → Fin p) (g : Fin p → Ty S.E q) (A : Ty S.E n) :
    substTy g (renameTy f A) = substTy (fun i => g (f i)) A :=
  Binding.TwoLevel.subst_rename _ (s := .ty) (γ := fun _ => n) (δ := fun _ => p) (θ := fun _ => q) (fun _ => f) (fun _ => g) A
theorem rename_subst {q} (f : Fin n → Ty S.E p) (g : Fin p → Fin q) (A : Ty S.E n) :
    renameTy g (substTy f A) = substTy (fun i => renameTy g (f i)) A :=
  Binding.TwoLevel.rename_subst _ (s := .ty) (γ := fun _ => n) (δ := fun _ => p) (θ := fun _ => q) (fun _ => f) (fun _ => g) A
theorem subst_subst {q} (f : Fin n → Ty S.E p) (g : Fin p → Ty S.E q) (A : Ty S.E n) :
    substTy g (substTy f A) = substTy (fun i => substTy g (f i)) A :=
  Binding.TwoLevel.subst_subst _ (s := .ty) (γ := fun _ => n) (δ := fun _ => p) (θ := fun _ => q) (fun _ => f) (fun _ => g) A

def liftRen (ρ : Fin n → Fin p) : Fin (n + 1) → Fin (p + 1) :=
  Fin.addCases (motive := fun _ => Fin (p + 1)) (fun i => (ρ i).castSucc) (Fin.natAdd p)

def liftSub (σ : Fin n → Ty S.E p) : Fin (n + 1) → Ty S.E (p + 1) :=
  Fin.addCases (motive := fun _ => Ty S.E (p + 1))
    (fun i => renameTy Fin.castSucc (σ i)) (fun j => tvar (Fin.natAdd p j))

theorem rename_inst (ρ : Fin n → Fin p) (C : Ty S.E (n + 1)) (B : Ty S.E n) :
    renameTy ρ (S.inst C B) = S.inst (renameTy (liftRen ρ) C) (renameTy ρ B) := by
  unfold inst
  rw [S.rename_subst, S.subst_rename]
  apply congrArg (fun f => substTy f C)
  funext i
  cases i using Fin.lastCases with
  | cast i => simp only [liftRen, addCases_one, snoc_castSucc]; rfl
  | last =>
    simp only [liftRen, addCases_one, snoc_last]
    exact (snoc_last _ _).symm

theorem subst_inst (σ : Fin n → Ty S.E p) (C : Ty S.E (n + 1)) (B : Ty S.E n) :
    substTy σ (S.inst C B) = S.inst (substTy (S.liftSub σ) C) (substTy σ B) := by
  unfold inst
  rw [S.subst_subst, S.subst_subst]
  apply congrArg (fun f => substTy f C)
  funext i
  cases i using Fin.lastCases with
  | cast i =>
    simp only [liftSub, addCases_one, snoc_castSucc, S.subst_rename]
    exact (S.subst_id (σ i)).symm
  | last =>
    simp only [liftSub, addCases_one, snoc_last]
    exact (snoc_last tvar (substTy σ B)).symm

def Renaming (Γ : Env S.E n m) (e : Tm S.E n m) (A : Ty S.E n) :=
  ∀ {p k} (Δ : Env S.E p k) (ρ : Fin n → Fin p) (r : Fin m → Fin k),
    (∀ i, Δ (r i) = renameTy ρ (Γ i)) → S.Has Δ (rename ρ r e) (renameTy ρ A)

def Substitution (Γ : Env S.E n m) (e : Tm S.E n m) (A : Ty S.E n) :=
  ∀ {p k} (Δ : Env S.E p k) (σ : Fin n → Ty S.E p) (s : Fin m → Tm S.E p k),
    (∀ i, S.Has Δ (s i) (substTy σ (Γ i))) →
    S.Has Δ (subst σ s e) (substTy σ A)

open scoped ETS.Binding.TwoLevel

private theorem rename_app {k} (ρ : Fin n → Fin p) (r : Fin m → Fin k) (f x : Tm S.E n m) :
    rename ρ r (app f x) =
      app (rename ρ r f) (rename ρ r x) := by
  simp only [rename, app, Binding.TwoLevel.rename]
  map_children ops

private theorem rename_lam {k} (ρ : Fin n → Fin p) (r : Fin m → Fin k) (A : Ty S.E n) (b : Tm S.E n (m+1)) :
    rename ρ r (lam A b) =
      lam (renameTy ρ A) (rename ρ (Fin.addCases (motive := fun _ => Fin (k + 1)) (fun i => (r i).castSucc) (Fin.natAdd k)) b) := by
  simp only [rename, renameTy, lam, Binding.TwoLevel.rename]
  map_children ops

theorem rename_arr (ρ : Fin n → Fin p) (A B : Ty S.E n) :
    renameTy ρ (arr A B) =
      arr (renameTy ρ A) (renameTy ρ B) := by
  simp only [renameTy, arr, Binding.TwoLevel.rename]
  map_children ops

theorem rename_all (ρ : Fin n → Fin p) (C : Ty S.E (n+1)) :
    renameTy ρ (all C) =
      all (renameTy (liftRen ρ) C) := by
  simp only [renameTy, all, Binding.TwoLevel.rename]
  map_children ops

private theorem rename_tabs {k} (ρ : Fin n → Fin p) (r : Fin m → Fin k) (b : Tm S.E (n+1) m) :
    rename ρ r (tabs b) =
      tabs (rename (liftRen ρ) r b) := by
  simp only [rename, tabs, Binding.TwoLevel.rename]
  map_children ops

private theorem rename_tapp {k} (ρ : Fin n → Fin p) (r : Fin m → Fin k) (e : Tm S.E n m) (A : Ty S.E n) :
    rename ρ r (tapp e A) =
      tapp (rename ρ r e) (renameTy ρ A) := by
  simp only [rename, renameTy, tapp, Binding.TwoLevel.rename]
  map_children ops

theorem subst_app {k} (σ : Fin n → Ty S.E p) (s : Fin m → Tm S.E p k) (f x : Tm S.E n m) :
    subst σ s (app f x) =
      app (subst σ s f) (subst σ s x) := by
  simp only [subst, app, Binding.TwoLevel.subst]
  map_children ops

theorem subst_lam {k} (σ : Fin n → Ty S.E p) (s : Fin m → Tm S.E p k) (A : Ty S.E n) (b : Tm S.E n (m+1)) :
    subst σ s (lam A b) =
      lam (substTy σ A) (subst σ (Fin.addCases (motive := fun _ => Tm S.E p (k + 1))
        (fun i => rename id Fin.castSucc (s i)) (fun j => var (Fin.natAdd k j))) b) := by
  simp only [subst, substTy, lam, Binding.TwoLevel.subst]
  map_children ops

theorem subst_arr (σ : Fin n → Ty S.E p) (A B : Ty S.E n) :
    substTy σ (arr A B) =
      arr (substTy σ A) (substTy σ B) := by
  simp only [substTy, arr, Binding.TwoLevel.subst]
  map_children ops

theorem subst_all (σ : Fin n → Ty S.E p) (C : Ty S.E (n+1)) :
    substTy σ (all C) =
      all (substTy (S.liftSub σ) C) := by
  simp only [substTy, all, Binding.TwoLevel.subst]
  map_children ops

theorem inst_lift (σ : Fin p → Ty S.E n) (C : Ty S.E (p+1)) (B : Ty S.E n) :
    S.inst (substTy (S.liftSub σ) C) B = substTy (snoc σ B) C := by
  unfold inst
  rw [S.subst_subst]
  have eq : (fun i => substTy (snoc tvar B) (S.liftSub σ i)) = snoc σ B := by
    funext i
    cases i using Fin.lastCases with
    | cast i => simp only [liftSub,addCases_one,snoc_castSucc,S.subst_rename,S.subst_id]
    | last => simp only [liftSub,addCases_one,snoc_last]; exact snoc_last tvar B
  rw [eq]

/-- Append the next type application's argument to the type arguments `σ` already supplied. -/
theorem specialize {σ : Fin p → Ty S.E n} {C : Ty S.E (p+1)}
    (h : S.Has Γ e (substTy σ (all C))) (B : Ty S.E n) :
    S.Has Γ (tapp e B) (substTy (snoc σ B) C) := by
  rw [S.subst_all] at h
  have t := S.tappTy h B
  rw [S.inst_lift] at t
  exact t

theorem subst_tabs {k} (σ : Fin n → Ty S.E p) (s : Fin m → Tm S.E p k) (b : Tm S.E (n+1) m) :
    subst σ s (tabs b) =
      tabs (subst (S.liftSub σ) (fun i => rename Fin.castSucc id (s i)) b) := by
  simp only [subst, tabs, Binding.TwoLevel.subst]
  map_children ops

theorem subst_tapp {k} (σ : Fin n → Ty S.E p) (s : Fin m → Tm S.E p k) (e : Tm S.E n m) (A : Ty S.E n) :
    subst σ s (tapp e A) =
      tapp (subst σ s e) (substTy σ A) := by
  simp only [subst, substTy, tapp, Binding.TwoLevel.subst]
  map_children ops

theorem rename_has (ext : S.Cases S.Renaming) (h : S.Has Γ e A) :
    S.Renaming Γ e A := by
  refine S.induct (P := S.Renaming) ext ?_ ?_ ?_ ?_ ?_ h
  · intro n m Γ i p k Δ ρ r ok
    rw [← ok i]
    exact S.varTy Δ (r i)
  · intro n m Γ A b B ih p k Δ ρ r ok
    rw [S.rename_lam, S.rename_arr]
    refine S.lamTy (ih (snoc Δ (renameTy ρ A)) ρ (liftRen r) ?_)
    intro i
    unfold liftRen
    rw [addCases_one]
    cases i using Fin.lastCases with
    | cast i => simp [ok]
    | last =>
      rw [snoc_last, snoc_last]
      exact snoc_last _ _
  · intro n m Γ f x A B _ ihf ihx p k Δ ρ r ok
    rw [S.rename_app]
    exact S.appTy (by rw [← S.rename_arr]; exact ihf Δ ρ r ok) (ihx Δ ρ r ok)
  · intro n m Γ b C ih p k Δ ρ r ok
    rw [S.rename_tabs, S.rename_all]
    refine S.tabsTy (Γ := Δ) (ih (S.weaken Δ) (liftRen ρ) r ?_)
    intro i
    simp only [weaken, ok, S.rename_rename, liftRen, addCases_one, snoc_castSucc]
  · intro n m Γ e B C ih p k Δ ρ r ok
    rw [S.rename_inst, S.rename_tapp]
    have h := ih Δ ρ r ok
    rw [S.rename_all] at h
    exact S.tappTy (C := renameTy (liftRen ρ) C) h (renameTy ρ B)

theorem subst_has (ren : S.Cases S.Renaming)
    (ext : S.Cases S.Substitution) (h : S.Has Γ e A) : S.Substitution Γ e A := by
  refine S.induct (P := S.Substitution) ext ?_ ?_ ?_ ?_ ?_ h
  · intro n m Γ i p k Δ σ s ok
    exact ok i
  · intro n m Γ A b B ih p k Δ σ s ok
    let up := Fin.addCases (motive := fun _ => Tm S.E p (k + 1))
      (fun i => rename id Fin.castSucc (s i)) (fun j => var (Fin.natAdd k j))
    rw [S.subst_lam, S.subst_arr]
    refine S.lamTy (ih (snoc Δ (substTy σ A)) σ up ?_)
    intro i
    unfold up
    rw [addCases_one]
    cases i using Fin.lastCases with
    | cast i =>
      rw [snoc_castSucc, snoc_castSucc]
      have hv := S.rename_has ren (ok i) (snoc Δ (substTy σ A)) id Fin.castSucc
        (fun j => (snoc_castSucc _ _ j).trans (S.rename_id (Δ j)).symm)
      rw [S.rename_id] at hv
      exact hv
    | last =>
      rw [snoc_last, snoc_last]
      have hv := S.varTy (snoc Δ (substTy σ A)) (Fin.last k)
      rw [snoc_last] at hv
      exact hv
  · intro n m Γ f x A B _ ihf ihx p k Δ σ s ok
    rw [S.subst_app]
    exact S.appTy (by rw [← S.subst_arr]; exact ihf Δ σ s ok) (ihx Δ σ s ok)
  · intro n m Γ b C ih p k Δ σ s ok
    rw [S.subst_tabs, S.subst_all]
    refine S.tabsTy (Γ := Δ) (ih (S.weaken Δ) (S.liftSub σ)
      (fun i => rename Fin.castSucc id (s i)) ?_)
    intro i
    have hv := S.rename_has ren (ok i) (S.weaken Δ) Fin.castSucc id (fun _ => rfl)
    simp only [weaken, S.subst_rename, liftSub, addCases_one, snoc_castSucc]
    rw [S.rename_subst] at hv
    exact hv
  · intro n m Γ e B C ih p k Δ σ s ok
    rw [S.subst_inst, S.subst_tapp]
    have h := ih Δ σ s ok
    rw [S.subst_all] at h
    exact S.tappTy (C := substTy (S.liftSub σ) C) h (substTy σ B)

/-- Instantiate term and type β-bodies while preserving the outer environment. -/
theorem subst_last (ren : S.Cases S.Renaming) (ext : S.Cases S.Substitution)
    {b} (body : S.Has (snoc Γ A) b B) (arg : S.Has Γ x A) :
    S.Has Γ (subst tvar (snoc var x) b) B := by
  have h := S.subst_has ren ext body Γ tvar (snoc var x) (by
    intro i; rw [S.subst_id]
    cases i using Fin.lastCases with
    | last => rw [snoc_last,snoc_last]; exact arg
    | cast i => rw [snoc_castSucc,snoc_castSucc]; exact S.varTy Γ i)
  rwa [S.subst_id] at h

theorem inst_body (ren : S.Cases S.Renaming) (ext : S.Cases S.Substitution)
    {b C} (body : S.Has (S.weaken Γ) b C) (A : Ty S.E n) :
    S.Has Γ (subst (snoc tvar A) var b) (S.inst C A) := by
  refine S.subst_has ren ext body Γ (snoc tvar A) var ?_
  intro i
  simp only [weaken,S.subst_rename,snoc_castSucc,S.subst_id]
  exact S.varTy Γ i

section
open ETS.Binding

theorem extend_arr (R : Syntax) {E n} (A B : Ty E n) :
    Signature.extendRight R (arr A B) =
      arr (Signature.extendRight R A) (Signature.extendRight R B) := by
  apply congrArg (Tree.node _); funext j; cases j <;> rfl

/-- Base derivations use the same rules after extension. The caller need only prove transport of
added rules. -/
theorem extend_has (R : Syntax) (extra : Component (S.E ⊕ₛ R))
    (ext : S.Cases (fun Γ e A => (Parts.mk (S.E ⊕ₛ R) extra).Has
      (Signature.extendRight R ∘ Γ) (Signature.extendRight R e) (Signature.extendRight R A)))
    (h : S.Has Γ e A) :
    (Parts.mk (S.E ⊕ₛ R) extra).Has (Signature.extendRight R ∘ Γ)
      (Signature.extendRight R e) (Signature.extendRight R A) := by
  let P := Parts.mk (S.E ⊕ₛ R) extra
  let embed := fun {i} (t : Tree (ops ⊕ₛ S.E).container i) => Signature.extendRight R t
  refine S.induct (P := fun Γ e A => P.Has (embed ∘ Γ) (embed e) (embed A))
    ext ?_ ?_ ?_ ?_ ?_ h
  · intro n m Γ i
    unfold embed var TwoLevel.var
    rw [Signature.extendRight_var]
    exact P.varTy (embed ∘ Γ) i
  · intro n m Γ A b B ih
    have eq : embed ∘ snoc Γ A = snoc (embed ∘ Γ) (embed A) := by
      funext i; cases i using Fin.lastCases <;> simp only [Function.comp_apply,snoc_castSucc,snoc_last]
    have l : embed (lam A b) = lam (embed A) (embed b) := by
      apply congrArg (Tree.node _); funext j; cases j <;> rfl
    rw [eq] at ih
    rw [l]; unfold embed; rw [extend_arr]; exact P.lamTy ih
  · intro n m Γ f x A B _ ihf ihx
    have a : embed (app f x) = app (embed f) (embed x) := by
      apply congrArg (Tree.node _); funext j; cases j <;> rfl
    unfold embed at ihf
    rw [extend_arr] at ihf
    rw [a]; exact P.appTy ihf ihx
  · intro n m Γ b C ih
    have eq : embed ∘ S.weaken Γ = P.weaken (embed ∘ Γ) :=
      funext fun i => TwoLevel.extendRight_rename R (s := .ty) (γ := fun _ => n)
        (δ := fun _ => n+1) (fun _ => Fin.castSucc) (Γ i)
    rw [eq] at ih
    exact P.tabsTy ih
  · intro n m Γ f B C ih
    have a : embed (tapp f B) = tapp (embed f) (embed B) := by
      apply congrArg (Tree.node _); funext j; cases j <;> rfl
    have eq : embed ∘ snoc tvar B = snoc tvar (embed B) := by
      funext i; cases i using Fin.lastCases <;>
        simp only [Function.comp_apply,snoc_castSucc,snoc_last,embed,tvar,TwoLevel.tvar,Signature.extendRight_var]
    have inst : embed (S.inst C B) = substTy (embed ∘ snoc tvar B) (embed C) :=
      TwoLevel.extendRight_subst R (s := .ty) (γ := fun _ => n+1)
        (δ := fun _ => n) (fun _ => snoc tvar B) C
    rw [a,inst,eq]
    exact P.tappTy (C := embed C) ih (embed B)
end

end Parts
end Languages.SystemF
