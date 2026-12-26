import Languages.STLC.System

/-!
`S` is the combined extension. Premises of `Has` admit both base and API derivations. `Cases`
gives proof obligations per added rule, taking premise derivations and induction hypotheses.
-/
namespace Languages.STLC
open ETS
open ETS.Binding (snoc snoc_castSucc snoc_last addCases_one)

structure Parts where
  E : Syntax
  extra : Component E

namespace Parts
variable (S : Parts)

abbrev rules := (host S.E).rules ⊕ᵢ S.extra.rules

variable {m : Nat} {Γ : Env S.E m} {e x : Tm S.E m} {A B : Ty S.E}

abbrev Has (Γ : Env S.E m) (e : Tm S.E m) (A : Ty S.E) :=
  Derives S.rules (.has Γ e A)

theorem varTy (Γ : Env S.E m) (i : Fin m) : S.Has Γ (var i) (Γ i) :=
  .apply (.inl ⟨.varTy m Γ i, ⟨rfl⟩⟩) (fun p => nomatch p)

theorem lamTy {b} (h : S.Has (snoc Γ A) b B) : S.Has Γ (lam A b) (arr A B) :=
  .apply (.inl ⟨.lamTy m Γ A b B, ⟨rfl⟩⟩) (by
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h)

theorem appTy (f : S.Has Γ e (arr A B)) (u : S.Has Γ x A) : S.Has Γ (app e x) B := by
  refine .apply (.inl ⟨.appTy m Γ e x A B, ⟨rfl⟩⟩) ?_
  intro i
  change Fin 2 at i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl
  · exact f
  · exact u

abbrev Cases (P : ∀ {m}, Env S.E m → Tm S.E m → Ty S.E → Prop) :=
  IC.Cases S.rules S.extra.rules (fun j => match j with | .has Δ t T => P Δ t T)

theorem induct {P : ∀ {m}, Env S.E m → Tm S.E m → Ty S.E → Prop}
    (ext : S.Cases P)
    (v : ∀ {m} (Γ : Env S.E m) i, P Γ (var i) (Γ i))
    (l : ∀ {m} (Γ : Env S.E m) A b B, P (snoc Γ A) b B → P Γ (lam A b) (arr A B))
    (a : ∀ {m} (Γ : Env S.E m) f x A B, S.Has Γ x A → P Γ f (arr A B) → P Γ x A → P Γ (app f x) B)
    (h : S.Has Γ e A) : P Γ e A := by
  refine IC.Cases.derive (P := fun j => match j with | .has Δ t T => P Δ t T) (IC.Cases.sum ?_ ext) h
  rintro _ ⟨r, eq⟩ ps ih
  cases r <;> obtain ⟨rfl⟩ := eq
  case varTy => exact v _ _
  case lamTy => exact l _ _ _ _ (ih (0 : Fin 1))
  case appTy => exact a _ _ _ _ _ (ps (1 : Fin 2)) (ih (0 : Fin 2)) (ih (1 : Fin 2))

def Renaming (Γ : Env S.E m) (e : Tm S.E m) (A : Ty S.E) :=
  ∀ {k} (Δ : Env S.E k) (ρ : Fin m → Fin k),
    (∀ i, Δ (ρ i) = Γ i) → S.Has Δ (rename ρ e) A

def Substitution (Γ : Env S.E m) (e : Tm S.E m) (A : Ty S.E) :=
  ∀ {k} (Δ : Env S.E k) (σ : Fin m → Tm S.E k),
    (∀ i, S.Has Δ (σ i) (Γ i)) → S.Has Δ (subst σ e) A

open scoped ETS.Binding.TwoLevel

private theorem rename_app {k} (r : Fin m → Fin k) (f x : Tm S.E m) :
    rename r (app f x) =
      app (rename r f) (rename r x) := by
  simp only [rename, app, Binding.TwoLevel.rename]
  map_children ops

private theorem rename_lam {k} (r : Fin m → Fin k) (A : Ty S.E) (b : Tm S.E (m+1)) :
    rename r (lam A b) =
      lam A (rename (Fin.addCases (motive := fun _ => Fin (k + 1)) (fun i => (r i).castSucc) (Fin.natAdd k)) b) := by
  simp only [rename, lam, Binding.TwoLevel.rename]
  map_children ops

private theorem subst_app {k} (s : Fin m → Tm S.E k) (f x : Tm S.E m) :
    subst s (app f x) =
      app (subst s f) (subst s x) := by
  simp only [subst, app, Binding.TwoLevel.subst]
  map_children ops

private theorem subst_lam {k} (s : Fin m → Tm S.E k) (A : Ty S.E) (b : Tm S.E (m+1)) :
    subst s (lam A b) =
      lam A (subst (Fin.addCases (motive := fun _ => Tm S.E (k + 1))
        (fun i => rename Fin.castSucc (s i)) (fun j => var (Fin.natAdd k j))) b) := by
  simp only [subst, lam, Binding.TwoLevel.subst]
  map_children ops

theorem rename_has (ext : S.Cases S.Renaming) (h : S.Has Γ e A) :
    S.Renaming Γ e A := by
  refine S.induct (P := S.Renaming) ext ?_ ?_ ?_ h
  · intro m Γ i k Δ ρ ok
    rw [← ok i]
    exact S.varTy Δ (ρ i)
  · intro m Γ A b B ih k Δ ρ ok
    let up := Fin.addCases (motive := fun _ => Fin (k + 1))
      (fun i => (ρ i).castSucc) (Fin.natAdd k)
    rw [S.rename_lam]
    refine S.lamTy (ih _ up ?_)
    intro i
    unfold up
    rw [addCases_one]
    cases i using Fin.lastCases with
    | cast i => simp [ok]
    | last =>
      rw [snoc_last, snoc_last]
      exact snoc_last Δ A
  · intro m Γ f x A B _ ihf ihx k Δ ρ ok
    rw [S.rename_app]
    exact S.appTy (ihf Δ ρ ok) (ihx Δ ρ ok)

theorem subst_has (ren : S.Cases S.Renaming)
    (ext : S.Cases S.Substitution) (h : S.Has Γ e A) : S.Substitution Γ e A := by
  refine S.induct (P := S.Substitution) ext ?_ ?_ ?_ h
  · intro m Γ i k Δ σ ok
    exact ok i
  · intro m Γ A b B ih k Δ σ ok
    let up := Fin.addCases (motive := fun _ => Tm S.E (k + 1))
      (fun i => rename Fin.castSucc (σ i)) (fun j => var (Fin.natAdd k j))
    rw [S.subst_lam]
    refine S.lamTy (ih _ up ?_)
    intro i
    unfold up
    rw [addCases_one]
    cases i using Fin.lastCases with
    | cast i =>
      rw [snoc_castSucc, snoc_castSucc]
      exact S.rename_has ren (ok i) _ Fin.castSucc (snoc_castSucc Δ A)
    | last =>
      rw [snoc_last, snoc_last]
      have hv := S.varTy (snoc Δ A) (Fin.last k)
      rw [snoc_last] at hv
      exact hv
  · intro m Γ f x A B _ ihf ihx k Δ σ ok
    rw [S.subst_app]
    exact S.appTy (ihf Δ σ ok) (ihx Δ σ ok)

end Parts
end Languages.STLC
