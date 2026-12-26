import Languages.SystemFC.Safety.Substitution.Telescope

/-! Simultaneous term substitution and three β-reductions. Treat a single binder as a branch
context of length one. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
section
variable {E : Syntax} [Decl E E] {g : Parameter E} {D : IC (Judgment E)} [CoreRules D g] {n u m p v w b c d : Nat}
  {Γ : Env E n u m} {Δ : Env E p v w}
  {σ : Fin n → Ty E p} {τ : Fin u → Co E p v} {θ : Fin m → Tm E p v w}
  {e : Tm E n u m} {A : Ty E n}

include g in
theorem varHas (ok : Derives D (.valid Γ)) (i : Fin m) : Derives D (.has Γ (var i) (Γ.terms i)) :=
  CoreRules.apply ⟨.tmVar _ _ _ Γ i,⟨rfl⟩⟩ (Fin.cases ok (fun i => nomatch i))

variable
  (image : ∀ {n u m}, Env E n u m → Tm E n u m → Ty E n → Prop)
  (useVar : ∀ {n u m} {Γ : Env E n u m} {e A}, Derives D (.valid Γ) →
    image Γ e A → Derives D (.has Γ e A))
  (wk : ∀ {n u m b c d} {Γ : Env E n u m} {e A}
    {ks : Fin b → Kind} {qs : Fin c → Eqn E (n+b)} {as : Fin d → Ty E (n+b)},
    Derives D (.valid (block Γ ks qs as)) → image Γ e A →
      image (block Γ ks qs as) (renameTm (Fin.castAdd b) (Fin.castAdd c) (Fin.castAdd d) e)
        (renameTy (Fin.castAdd b) A))
  (new : ∀ {n u m} (Γ : Env E n u m) i, Derives D (.valid Γ) → image Γ (var i) (Γ.terms i))

def Maps (D : IC (Judgment E)) [SubstRules D] (Γ : Env E n u m) (Δ : Env E p v w)
    (σ : Fin n → Ty E p) (τ : Fin u → Co E p v) (θ : Fin m → Tm E p v w) :=
  SubstRules.stores D Γ Δ σ ∧ Derives D (.valid Δ) ∧
  (∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) ∧
  (∀ i, Derives D (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs))) ∧
  (∀ i, image Δ (θ i) (substTy σ (Γ.terms i)))

variable [KindRules D] [SubstRules D]
include g wk new in
private theorem mapsBlock {ks : Fin b → Kind} {qs : Fin c → Eqn E (n+b)}
    {as : Fin d → Ty E (n+b)} (src : Derives D (.valid (block Γ ks qs as)))
    (f : Maps image D Γ Δ σ τ θ) :
    Maps image D (block Γ ks qs as) (block Δ ks (fun i => (qs i).map (substTy (upTy σ b)))
      (fun i => substTy (upTy σ b) (as i))) (upTy σ b) (upCo τ b c) (upTm θ b c d) := by
  obtain ⟨inc,ok,ty,co,tm⟩ := f
  have dst := blockValid (SubstRules.kind inc) src ok ty
  refine ⟨SubstRules.lift inc,dst,blockKinds dst ty,blockEvidence dst co (fun i => rfl),?_⟩
  intro i
  rw [blockTerms]
  cases i using Fin.addCases with
  | left i =>
    simp only [upTm,joinVec,Fin.addCases_left,upManyWeak]
    exact wk dst (tm i)
  | right i =>
    have h := new _ (i.natAdd w) dst
    simp only [blockTerms,upTm,joinVec,Fin.addCases_right] at h ⊢
    exact h

def TermMap (D : IC (Judgment E)) [SubstRules D] (P : ∀ {i}, Tree (ops ⊕ₛ E).container i → Prop) : Judgment E → Prop
    | .has Γ e A => P e → ∀ {p v w} {Δ : Env E p v w} {σ τ θ}, Maps image D Γ Δ σ τ θ →
      Derives D (.has Δ (subst σ τ θ e) (substTy σ A))
    | _ => True

include g wk new useVar in
theorem termMapCases (P : ∀ {i}, Tree (ops ⊕ₛ E).container i → Prop)
    (subtree : ∀ {i a f}, P (Tree.node (i := i) a f) → ∀ j, P (f j)) :
    IC.Cases D (IC.collect (typing (env := g))) (TermMap image D P) := by
  have ofScope {γ δ : V.Scope .tm} {x : (ops ⊕ₛ E).Term .tm γ} {h : γ = δ} :
      P (inScope x h) → P x := by cases h; exact id
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals
    intro safe p v w Δ σ τ θ map
    obtain ⟨inc,ok,ty,co,tm⟩ := map
  case tmVar => exact useVar ok (tm _)
  case tmApp =>
    have l := ih (0 : Fin 2) (ofScope (subtree safe true)) ⟨inc,ok,ty,co,tm⟩
    simp only [fn,bin,substApp,substConstant] at l
    rw [substAppTm]; exact appHas l (ih (1 : Fin 2) (ofScope (subtree safe false)) ⟨inc,ok,ty,co,tm⟩)
  case tmTApp =>
    have l := ih (0 : Fin 2) (ofScope (subtree safe true)) ⟨inc,ok,ty,co,tm⟩
    rw [substAll] at l
    rw [substTapp,substInst]
    exact tappHas l (SubstRules.kind inc (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) (ps (1 : Fin 2)) ok ty)
  case tmCApp =>
    have l := ih (0 : Fin 2) (ofScope (subtree safe true)) ⟨inc,ok,ty,co,tm⟩
    simp only [propTy,bin,substApp,substConstant] at l
    rw [substCapp]; exact cappHas l (SubstRules.co inc (ps (1 : Fin 2)) ok ty co)
  case tmCast =>
    rw [substCast]
    exact castHas (ih (0 : Fin 2) (ofScope (subtree safe true)) ⟨inc,ok,ty,co,tm⟩) (SubstRules.co inc (ps (1 : Fin 2)) ok ty co)
  case tmData =>
    rename_i decl
    rw [substData,closedTy]
    exact CoreRules.apply ⟨.tmData _ _ _ _ _ _ _ _ Δ _ decl,⟨rfl⟩⟩ (Fin.cases ok (fun i => nomatch i))
  case tmContra =>
    rename_i neq
    rw [substContra,closedCo]
    exact CoreRules.apply ⟨.tmContra _ _ _ Δ _ _ _ _ neq,⟨rfl⟩⟩
      (Fin.cases (ps (0 : Fin 2)) (Fin.cases (SubstRules.kind inc (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) (ps (1 : Fin 2)) ok ty) (fun i => nomatch i)))
  case tmAbs =>
    rename_i Γ A x B
    have mapped := mapsBlock image wk new (Γ := Γ) (ks := Fin.elim0) (qs := Fin.elim0)
      (as := fun _ : Fin 1 => A) (SubstRules.valid (ps (0 : Fin 1))) ⟨inc,ok,ty,co,tm⟩
    have body := ih (0 : Fin 1) (ofScope (subtree safe false)) mapped
    simp only [substLam,fn,bin,substApp,substConstant,upZero] at body ⊢
    exact CoreRules.apply ⟨.tmAbs _ _ _ Δ _ _ _,⟨rfl⟩⟩ (Fin.cases body (fun i => nomatch i))
  case tmTAbs =>
    rename_i Γ k x A
    have mapped := mapsBlock image wk new (Γ := Γ) (ks := fun _ : Fin 1 => k)
      (qs := Fin.elim0) (as := Fin.elim0) (SubstRules.valid (ps (0 : Fin 1))) ⟨inc,ok,ty,co,tm⟩
    rw [substTabs,substAll,← upOne]
    exact tabsHas (ih (0 : Fin 1) (ofScope (subtree safe ())) mapped)
  case tmCAbs =>
    rename_i Γ k r A B x T
    have mapped := mapsBlock image wk new (Γ := Γ) (ks := Fin.elim0)
      (qs := fun _ : Fin 1 => ⟨k,r,A,B⟩) (as := Fin.elim0)
      (SubstRules.valid (ps (0 : Fin 1))) ⟨inc,ok,ty,co,tm⟩
    have body := ih (0 : Fin 1) (ofScope (subtree safe (.inr ()))) mapped
    simp only [substCabs,propTy,bin,substApp,substConstant,upZero] at body ⊢
    exact CoreRules.apply ⟨.tmCAbs _ _ _ Δ _ _ _ _ _ _,⟨rfl⟩⟩ (Fin.cases body (fun i => nomatch i))
  case tmCase =>
    rename_i z l Γ ks b c d ds ts rhs A x a side
    rw [substCases]
    refine CoreRules.apply ⟨.tmCase _ _ _ z l Δ ks b c d ds (fun i => substTy σ (ts i)) _ _ _ a side,⟨rfl⟩⟩ ?_
    rintro (i | i)
    · have scrut := ih (.inl (0 : Fin 2)) (ofScope (subtree safe (.inl false))) ⟨inc,ok,ty,co,tm⟩
      rw [substApps] at scrut
      exact Fin.cases scrut (Fin.cases (SubstRules.kind inc (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) (ps (.inl (1 : Fin 2))) ok ty) (fun j => nomatch j)) i
    · have mapped := mapsBlock image wk new (Γ := Γ) (ks := (ds i).locals)
        (qs := fun j => ((ds i).eqs j).map (substTy (upTy ts (b i))))
        (as := fun j => substTy (upTy ts (b i)) ((ds i).fields j))
        (SubstRules.valid (ps (.inr i))) ⟨inc,ok,ty,co,tm⟩
      have body := ih (.inr i) (ofScope (subtree safe (.inr i))) mapped
      simp only [Eqn.map,branchSubst,upManyWeak] at body
      exact body
end

variable {g : Parameter baseSyntax} {n u m p v w b c d : Nat}
  {Γ : Env baseSyntax n u m} {Δ : Env baseSyntax p v w}
  {σ : Fin n → Ty baseSyntax p} {τ : Fin u → Co baseSyntax p v} {θ : Fin m → Tm baseSyntax p v w}
  {e : Tm baseSyntax n u m} {A : Ty baseSyntax n}

section
variable
  (image : ∀ {n u m}, Env baseSyntax n u m → Tm baseSyntax n u m → Ty baseSyntax n → Prop)
  (useVar : ∀ {n u m} {Γ : Env baseSyntax n u m} {e A}, Holds g (.valid Γ) →
    image Γ e A → Holds g (.has Γ e A))
  (wk : ∀ {n u m b c d} {Γ : Env baseSyntax n u m} {e A}
    {ks : Fin b → Kind} {qs : Fin c → Eqn baseSyntax (n+b)} {as : Fin d → Ty baseSyntax (n+b)},
    Holds g (.valid (block Γ ks qs as)) → image Γ e A →
      image (block Γ ks qs as) (renameTm (Fin.castAdd b) (Fin.castAdd c) (Fin.castAdd d) e)
        (renameTy (Fin.castAdd b) A))
  (new : ∀ {n u m} (Γ : Env baseSyntax n u m) i, Holds g (.valid Γ) → image Γ (var i) (Γ.terms i))

include wk new useVar in
private theorem termMap (h : Holds g (.has Γ e A)) (f : Maps image (Base g).staticRules Γ Δ σ τ θ) :
    Holds g (.has Δ (subst σ τ θ e) (substTy σ A)) := by
  exact (IC.Cases.sum (termMapCases (D := (Base g).staticRules) image useVar wk new
    (fun _ => True) (fun _ _ => trivial)) .empty).derive h trivial f
end

theorem termRename (h : Holds g (.has Γ e A)) (ok : Holds g (.valid Δ))
    (ρ : Fin n → Fin p) (ι : Fin u → Fin v) (ξ : Fin m → Fin w)
    (f : ∀ i, Δ.types (ρ i) = Γ.types i)
    (cs : ∀ i, Δ.cos (ι i) = (Γ.cos i).map (renameTy ρ))
    (ts : ∀ i, Δ.terms (ξ i) = renameTy ρ (Γ.terms i)) :
    Holds g (.has Δ (renameTm ρ ι ξ e) (renameTy ρ A)) := by
  rw [renameTmSub,renameAsSubst]
  rw [show renameTy (E := baseSyntax) ρ = substTy (tvar ∘ ρ) from funext (renameAsSubst ρ)] at cs ts
  refine termMap (fun Γ e A => ∃ i, e = var i ∧ Γ.terms i = A) ?_ ?_ ?_ h
    ⟨trivial,ok,?_,?_,fun i => ⟨ξ i,rfl,ts i⟩⟩
  · rintro _ _ _ Γ _ _ ok ⟨i,rfl,rfl⟩; exact varHas ok i
  · rintro _ _ _ _ _ d Γ _ _ ks qs as _ ⟨i,rfl,rfl⟩
    exact ⟨i.castAdd d,rfl,by rw [blockTerms,joinVec,Fin.addCases_left]⟩
  · exact fun _ i _ => ⟨i,rfl,rfl⟩
  · intro i; rw [← f]; exact kindVar ok _
  · intro i
    have a := coVar ok (ι i)
    rw [cs] at a
    exact a

theorem termSubst (h : Holds g (.has Γ e A)) (ok : Holds g (.valid Δ))
    (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, Holds g (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs)))
    (ts : ∀ i, Holds g (.has Δ (θ i) (substTy σ (Γ.terms i)))) :
    Holds g (.has Δ (subst σ τ θ e) (substTy σ A)) := by
  refine termMap (fun Γ e A => Holds g (.has Γ e A)) (fun _ a => a) ?_
    (fun Γ i ok => varHas ok i) h ⟨trivial,ok,f,cs,ts⟩
  intro _ _ _ b c d Γ e A ks qs as ok a
  apply termRename a ok
  · intro i; rw [blockTypes,joinVec,Fin.addCases_left]
  · intro i; rw [blockCos,joinVec,Fin.addCases_left]
  · intro i; rw [blockTerms,joinVec,Fin.addCases_left]

theorem betaPreserves {B} {t : Tm baseSyntax n u (m+1)}
    (h : Holds g (.has Γ (app (lam A t) e) B)) :
    Holds g (.has Γ (subst tvar cvar (snoc var e) t) B) := by
  obtain ⟨_,f,x⟩ := appInv h
  obtain ⟨_,eq,body⟩ := lamInv f
  obtain ⟨_,rfl,rfl⟩ := binInj eq
  have ok := validOfHas x
  rw [← substId B]
  refine termSubst body ok (kindVar ok) ?_ ?_
  · intro i; simp only [Env.cos,substId]; exact coVar ok i
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Env.terms,snoc_last,substId]; exact x
    | cast i => simp only [Env.terms,snoc_castSucc,substId]; exact varHas ok i

theorem tBetaPreserves {k B} {t : Tm baseSyntax (n+1) u m}
    (h : Holds g (.has Γ (tapp (tabs k t) A) B)) :
    Holds g (.has Γ (subst (snoc tvar A) cvar var t) B) := by
  obtain ⟨_,_,rfl,f,x⟩ := tappInv h
  obtain ⟨_,eq,body⟩ := tabsInv f
  obtain ⟨rfl,rfl⟩ := allInj eq
  have ok := validOfKind x
  refine termSubst body ok ?_ ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Env.types,snoc_last]; exact x
    | cast i => simp only [Env.types,snoc_castSucc]; exact kindVar ok i
  · intro i; simp only [Env.cos,Eqn.map,substWeak,snoc_castSucc,substId]; exact coVar ok i
  · intro i; simp only [Env.terms,substWeak,snoc_castSucc,substId]; exact varHas ok i

theorem cBetaPreserves {k r B C γ} {t : Tm baseSyntax n (u+1) m}
    (h : Holds g (.has Γ (capp (cabs k r A B t) γ) C)) :
    Holds g (.has Γ (subst tvar (snoc cvar γ) var t) C) := by
  obtain ⟨_,_,_,_,f,x⟩ := cappInv h
  obtain ⟨_,eq,body⟩ := cabsInv f
  obtain ⟨_,dom,rfl⟩ := binInj eq
  obtain ⟨heads,rfl,rfl⟩ := binInj dom
  cases heads
  have ok := validOfHas f
  rw [← substId C]
  refine termSubst body ok (kindVar ok) ?_ ?_
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Env.cos,snoc_last,substId]; exact x
    | cast i => simp only [Env.cos,snoc_castSucc,substId]; exact coVar ok i
  · intro i; simp only [Env.terms,substId]; exact varHas ok i

end Languages.SystemFC.Base
