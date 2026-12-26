import Languages.SystemFC.Safety.Substitution.Binding
import Languages.SystemFC.Safety.Preservation.Casts

/-! Simultaneous evidence substitution. Use the same derivation induction for variables mapped to
variables or to arbitrary evidence. First derive weakening under universal types from the
former case. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Role Kind
section
variable {E : Syntax} [Decl E E] {g : Parameter E} {D : IC (Judgment E)} [CoreRules D g] [KindRules D] {n u m p v w b : Nat} {Γ : Env E n u m}
  {Δ : Env E p v w} {A B : Ty E n} {γ : Co E n u} {r : Role}
  {σ : Fin n → Ty E p} {τ : Fin u → Co E p v}

omit [Decl E E] in
theorem upWeak (σ : Fin n → Ty E p) (a : Ty E n) :
    substTy (up σ) (renameTy Fin.castSucc a) = renameTy Fin.castSucc (substTy σ a) := by
  rw [substWeak,renameAsSubst Fin.castSucc (substTy σ a),substComp]
  simp only [up,snoc_castSucc,renameAsSubst]

include g

theorem upKinds (ok : Derives D (.valid Δ)) (f : ∀ i, Derives D (.kind Δ (σ i) (Γ.types i)))
    (k : Kind) : ∀ i, Derives D (.kind (.ty Δ k) (up σ i) ((Γ.ty k).types i)) := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    have h := kindVar (validTy ok k) (Fin.last p)
    simp only [up,Env.types,snoc_last] at h ⊢
    exact h
  | cast i =>
    simp only [up,Env.types,snoc_castSucc]
    exact KindRules.rename (f i) (validTy ok k) (fun _ t _ _ _ => (t ..).mpr) Fin.castSucc (fun j => snoc_castSucc _ _ j)

def CoMap (D : IC (Judgment E)) (inc : ∀ {n u m p v w}, Env E n u m → Env E p v w → Prop)
    (image : ∀ {n u m}, Env E n u m → Co E n u → Eqn E n → Prop) : Judgment E → Prop
    | @Judgment.coEq _ n u _ Γ γ r A B =>
      ∀ {p v w} {Δ : Env E p v w} {σ : Fin n → Ty E p} {τ : Fin u → Co E p v},
      Derives D (.valid Δ) → inc Γ Δ → (∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) →
      (∀ i, image Δ (τ i) ((Γ.cos i).map (substTy σ))) →
      Derives D (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B))
    | _ => True

theorem coMapCases (inc : ∀ {n u m p v w}, Env E n u m → Env E p v w → Prop)
    (extend : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w},
      inc Γ Δ → ∀ k, inc (.ty Γ k) (.ty Δ k))
    (kindSubst : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w} {A k} {σ : Fin n → Ty E p},
      Derives D (.kind Γ A k) → Derives D (.valid Δ) → inc Γ Δ →
      (∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) → Derives D (.kind Δ (substTy σ A) k))
    (image : ∀ {n u m}, Env E n u m → Co E n u → Eqn E n → Prop)
    (useVar : ∀ {n u m} {Γ : Env E n u m} {γ q}, Derives D (.valid Γ) →
      image Γ γ q → Derives D (.coEq Γ γ q.r q.lhs q.rhs))
    (wk : ∀ {n u m} {Γ : Env E n u m} {γ q}, Derives D (.valid Γ) →
      image Γ γ q → ∀ k, image (.ty Γ k) (renameCo Fin.castSucc id γ) (q.map (renameTy Fin.castSucc))) :
    IC.Cases D (IC.collect (typing (env := g))) (CoMap D inc image) := by
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals intro p v w Δ σ τ ok incl f cs
  case coVar => exact useVar ok (cs _)
  case coSub => rw [substSub]; exact coSub (ih (0 : Fin 1) ok incl f cs)
  case coSym => rw [substSym]; exact coSym (ih (0 : Fin 1) ok incl f cs)
  case coTrans => rw [substTrans]; exact coTrans (ih (0 : Fin 2) ok incl f cs) (ih (1 : Fin 2) ok incl f cs)
  case coRefl => rw [substRefl]; exact coRefl (kindSubst (ps (0 : Fin 1)) ok incl f)
  case coPhantom =>
    rw [substPhantom]
    exact coPhantom (kindSubst (ps (0 : Fin 2)) ok incl f) (kindSubst (ps (1 : Fin 2)) ok incl f)
  case coAxiom =>
    rename_i l ks q n u m Γ a ts decl
    rw [substAxiomCo,substComp,substComp]
    refine CoreRules.apply ⟨.coAxiom l ks q _ _ _ Δ a (fun i => substTy σ (ts i)) decl,⟨rfl⟩⟩ ?_
    rintro (i | i)
    · exact Fin.cases ok (fun j => nomatch j) i
    · exact kindSubst (ps (.inr i)) ok incl f
  case coTyCon | coFamily =>
    have l := kindSubst (ps (.inl (0 : Fin 2))) ok incl f
    have d := kindSubst (ps (.inl (1 : Fin 2))) ok incl f
    first
    | rename_i roles
      simp only [substApps,substTyConCo] at l d ⊢
      exact coTyCon roles l d (fun i => ih (.inr i) ok incl f cs)
    | simp only [substFamily,substFamilyCo] at l d ⊢
      exact coFamily l d (fun i => ih (.inr i) ok incl f cs)
  case coApp =>
    have l := kindSubst (ps (2 : Fin 4)) ok incl f
    have d := kindSubst (ps (3 : Fin 4)) ok incl f
    simp only [substApp,substAppCo] at l d ⊢
    exact coApp (ih (0 : Fin 4) ok incl f cs) (ih (1 : Fin 4) ok incl f cs) l d
  case coAll =>
    rename_i k γ r A B
    rw [substAllCo,upOne,substAll,substAll]
    have f' := upKinds ok f k
    refine coAll (ih (0 : Fin 3) (validTy ok k) (extend incl k) f' ?_)
      (kindSubst (ps (1 : Fin 3)) (validTy ok k) (extend incl k) f') (kindSubst (ps (2 : Fin 3)) (validTy ok k) (extend incl k) f')
    intro i
    unfold upCo joinVec
    erw [Fin.addCases_left]
    simp only [Env.cos,Eqn.map,upWeak]
    exact wk ok (cs i) k
  case coNth =>
    rename_i cond
    have co := ih (0 : Fin 1) ok incl f cs
    simp only [substApps] at co
    rw [substNth]; exact coNth cond.1 cond.2 co _
  case coLeft | coRight =>
    have co := ih (0 : Fin 3) ok incl f cs
    simp only [substApp] at co
    have x := kindSubst (ps (1 : Fin 3)) ok incl f
    have y := kindSubst (ps (2 : Fin 3)) ok incl f
    first
    | rw [substLeft]
      exact CoreRules.apply ⟨.coLeft _ _ _ Δ _ _ _ _ _ _,⟨rfl⟩⟩
        (Fin.cases co (Fin.cases x (Fin.cases y (fun i => nomatch i))))
    | rw [substRight]
      exact CoreRules.apply ⟨.coRight _ _ _ Δ _ _ _ _ _ _,⟨rfl⟩⟩
        (Fin.cases co (Fin.cases x (Fin.cases y (fun i => nomatch i))))
  case coInst =>
    have co := ih (0 : Fin 2) ok incl f cs
    rw [substAll,substAll] at co
    rw [substInstCo,substInst,substInst]
    exact CoreRules.apply ⟨.coInst _ _ _ Δ _ _ _ _ _ _,⟨rfl⟩⟩
      (Fin.cases co (Fin.cases (kindSubst (ps (1 : Fin 2)) ok incl f) (fun i => nomatch i)))

end

variable {g : Parameter baseSyntax} {n u m p v w b : Nat} {Γ : Env baseSyntax n u m}
  {Δ : Env baseSyntax p v w} {A B : Ty baseSyntax n} {γ : Co baseSyntax n u} {r : Role}
  {σ : Fin n → Ty baseSyntax p} {τ : Fin u → Co baseSyntax p v}

private theorem coMap
    (image : ∀ {n u m}, Env baseSyntax n u m → Co baseSyntax n u → Eqn baseSyntax n → Prop)
    (useVar : ∀ {n u m} {Γ : Env baseSyntax n u m} {γ q}, Holds g (.valid Γ) →
      image Γ γ q → Holds g (.coEq Γ γ q.r q.lhs q.rhs))
    (wk : ∀ {n u m} {Γ : Env baseSyntax n u m} {γ q}, Holds g (.valid Γ) →
      image Γ γ q → ∀ k, image (.ty Γ k) (renameCo Fin.castSucc id γ) (q.map (renameTy Fin.castSucc)))
    (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ))
    (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, image Δ (τ i) ((Γ.cos i).map (substTy σ))) :
    Holds g (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B)) := by
  exact (IC.Cases.sum (coMapCases (D := (Base g).staticRules) (fun _ _ => True)
    (fun _ _ => trivial) (fun a ok _ => kindSubst a ok) image useVar wk) .empty).derive h ok trivial f cs

theorem coRename (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ))
    (ρ : Fin n → Fin p) (ι : Fin u → Fin v) (f : ∀ i, Δ.types (ρ i) = Γ.types i)
    (cs : ∀ i, Δ.cos (ι i) = (Γ.cos i).map (renameTy ρ)) :
    Holds g (.coEq Δ (renameCo ρ ι γ) r (renameTy ρ A) (renameTy ρ B)) := by
  rw [renameCoSub,renameAsSubst,renameAsSubst]
  rw [show renameTy (E := baseSyntax) ρ = substTy (tvar ∘ ρ) from funext (renameAsSubst ρ)] at cs
  refine coMap (fun Γ γ q => ∃ i, γ = cvar i ∧ Γ.cos i = q) ?_ ?_ h ok ?_
    (fun i => ⟨ι i,rfl,cs i⟩)
  · rintro _ _ _ Γ _ _ ok ⟨i,rfl,rfl⟩; exact coVar ok i
  · rintro _ _ _ Γ _ _ _ ⟨i,rfl,rfl⟩ k; exact ⟨i,rfl,rfl⟩
  · intro i; rw [← f i]; exact kindVar ok _

theorem coSubst (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ))
    (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, Holds g (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs))) :
    Holds g (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B)) := by
  refine coMap (fun Γ γ q => Holds g (.coEq Γ γ q.r q.lhs q.rhs))
    (fun _ a => a) ?_ h ok f cs
  intro _ _ _ Γ γ q ok a k
  exact coRename a (validTy ok k) Fin.castSucc id (fun i => snoc_castSucc _ _ i) (fun _ => rfl)

end Languages.SystemFC.Base
