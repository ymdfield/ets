import Languages.SystemFC.LocalState.Typing.Regularity
import Languages.SystemFC.Safety.Substitution.Evidence

/-! Type `sameState` evidence with an empty cell sequence. Evidence substitution ignores store
contents and preserves only region names even under type variable binders. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open scoped Base
open Base (validTy kindVar coVar substCo substApp substConstant renameCoSub renameAsSubst)
variable {g : WithPrelude source} {n u m p v w : Nat} {Γ : Env ops n u m}
  {Δ : Env ops p v w} {s t A B : Ty ops n} {γ : Co ops n u} {r : Role}
  {σ : Fin n → Ty ops p} {τ : Fin u → Co ops p v}

theorem resultEq (co : Holds g (.coEq Γ γ R (st s A) (st t B))) :
    Holds g (.coEq Γ (resultCo γ) R A B) :=
  .apply (.inr (.inl ⟨.resultEq _ _ _ Γ γ s A t B,⟨rfl⟩⟩)) (Fin.cases co (fun i => nomatch i))

private theorem substState (σ : Fin n → Ty ops p) (τ : Fin u → Co ops p v) (γ : Co ops n u) :
    substCo σ τ (stateCo γ) = stateCo (substCo σ τ γ) := by
  unfold substCo stateCo Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i; freeSub

private theorem substResult (σ : Fin n → Ty ops p) (τ : Fin u → Co ops p v) (γ : Co ops n u) :
    substCo σ τ (resultCo γ) = resultCo (substCo σ τ γ) := by
  unfold substCo resultCo Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i; freeSub

private theorem coMap
    (image : ∀ {n u m}, Env ops n u m → Co ops n u → Eqn ops n → Prop)
    (useVar : ∀ {n u m} {Γ : Env ops n u m} {γ q}, Holds g (.valid Γ) →
      image Γ γ q → Holds g (.coEq Γ γ q.r q.lhs q.rhs))
    (wk : ∀ {n u m} {Γ : Env ops n u m} {γ q}, Holds g (.valid Γ) →
      image Γ γ q → ∀ k, image (.ty Γ k) (renameCo Fin.castSucc id γ) (q.map (renameTy Fin.castSucc)))
    (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ)) (inc : Includes Γ Δ)
    (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, image Δ (τ i) ((Γ.cos i).map (substTy σ))) :
    Holds g (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B)) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.CoMap (rules g) Includes image) from
    cases.derive h ok inc f cs
  refine staticCases (Base.coMapCases Includes Includes.ty
    (fun a ok inc f => kindSubst a ok inc f) image useVar wk) ?_
  rintro j ⟨a,b⟩ _ ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    intro p v w Δ σ τ ok incl f cs
    have eq := ih (0 : Fin 1) ok incl f cs
    simp only [st,bin,substApp,substConstant] at eq
  case stateEq => rw [substState]; exact stateEq eq
  case resultEq => rw [substResult]; exact resultEq eq

theorem coRename (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ)) (inc : Includes Γ Δ)
    (ρ : Fin n → Fin p) (ι : Fin u → Fin v) (f : ∀ i, Δ.types (ρ i) = Γ.types i)
    (cs : ∀ i, Δ.cos (ι i) = (Γ.cos i).map (renameTy ρ)) :
    Holds g (.coEq Δ (renameCo ρ ι γ) r (renameTy ρ A) (renameTy ρ B)) := by
  rw [renameCoSub,renameAsSubst,renameAsSubst]
  rw [show renameTy (E := ops) ρ = substTy (tvar ∘ ρ) from funext (renameAsSubst ρ)] at cs
  refine coMap (fun Γ γ q => ∃ i, γ = cvar i ∧ Γ.cos i = q) ?_ ?_ h ok inc ?_
    (fun i => ⟨ι i,rfl,cs i⟩)
  · rintro _ _ _ Γ _ _ ok ⟨i,rfl,rfl⟩; exact coVar ok i
  · rintro _ _ _ Γ _ _ _ ⟨i,rfl,rfl⟩ k; exact ⟨i,rfl,rfl⟩
  · intro i; rw [← f i]; exact kindVar ok _

theorem coSubst (h : Holds g (.coEq Γ γ r A B)) (ok : Holds g (.valid Δ)) (inc : Includes Γ Δ)
    (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, Holds g (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs))) :
    Holds g (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B)) := by
  refine coMap (fun Γ γ q => Holds g (.coEq Γ γ q.r q.lhs q.rhs))
    (fun _ a => a) ?_ h ok inc f cs
  intro _ _ _ Γ γ q ok a k
  exact coRename a (validTy ok k) (fun _ => unusedTy.mp) Fin.castSucc id
    (fun i => snoc_castSucc _ _ i) (fun _ => rfl)

variable {l j b : Nat} {xs : Fin l → Ty ops n} {ys : Fin j → Ty ops n}

theorem replaceCells : Includes (extendStore Γ b xs) (extendStore Γ b ys) := by
  intro a fresh k ts mem
  rcases List.mem_cons.mp mem with eq|mem
  · cases (storeInj eq).1; exact fresh _ ys List.mem_cons_self
  · exact fresh k ts (List.mem_cons_of_mem _ mem)

theorem coCells (eq : Holds g (.coEq (extendStore Γ b xs) γ r A B))
    (ok : Holds g (.valid (extendStore Γ b ys))) :
    Holds g (.coEq (extendStore Γ b ys) γ r A B) := by
  have moved := coRename eq ok replaceCells id id (fun _ => rfl)
    (fun i => by simp only [Eqn.map,Base.renameId]; rfl)
  have same : renameCo id id γ = γ := by
    refine Eq.trans ?_ (V.rename_id _ γ)
    unfold renameCo
    congr 1
    funext s h; cases s <;> first | contradiction | rfl
  simpa only [Base.renameId,same] using moved

theorem emptyStore (ok : Holds g (.valid Γ)) (fresh : unused Γ b) :
    Holds g (.valid (extendStore Γ b (size := 0) Fin.elim0)) := by
  refine .apply (.inr (.inl ⟨.ctxRegion 0 _ _ _ Γ b Fin.elim0 fresh,⟨rfl⟩⟩)) ?_
  rintro (i|i)
  · exact Fin.cases ok (fun j => nomatch j) i
  · nomatch i

theorem sameStateOf (wf : PreservationReq g)
    (eq : Holds g (.coEq (extendStore Γ b xs) γ N (region (.live b)) s)) :
    sameState (Holds g) Γ b s := by
  obtain ⟨_,a,_⟩ := coRegular wf eq
  obtain ⟨fresh,ok,_⟩ := validStoreInv (validOfKind a)
  exact ⟨γ,coCells eq (emptyStore ok fresh)⟩

end Languages.SystemFC.WithST
