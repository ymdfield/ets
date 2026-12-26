import Languages.SystemF.Safety.Base
import Languages.SystemF.API.Fix

/-! Both `fix` and `fix @A` are values. Applying the latter to a term takes one step. Supply
`Parts.compose` with this two-stage application and preservation for fixed-point unfolding. -/
namespace Languages.SystemF.WithFix
open ETS ETS.Binding

abbrev parts : Parts := ⟨Fix.ops, Fix.component⟩

theorem fix_typed {n m} (Γ : Env Fix.ops n m) : parts.Has Γ Fix.fix Fix.scheme :=
  .apply (.inr ⟨_,_,_,⟨rfl⟩⟩) (fun i => nomatch i)

theorem compat : parts.Compatible := by
  constructor
  · rintro _ ⟨n,m,Γ,⟨rfl⟩⟩ _ _ p k Δ ρ r _
    have h : renameTy ρ (Fix.scheme (E := Fix.ops)) = Fix.scheme := by
      unfold Fix.scheme
      rw [parts.rename_all,parts.rename_arr,parts.rename_arr]
      have e : Parts.liftRen ρ (Fin.last n) = Fin.last p := by
        simp only [Parts.liftRen,addCases_one,snoc_last]; rfl
      let X := tvar (E := Fix.ops) (Parts.liftRen ρ (Fin.last n))
      change all (arr (arr X X) X) = _
      unfold X
      rw [e]
    rw [h]
    have e : rename ρ r (Fix.fix (E := Fix.ops)) = Fix.fix := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [e]; exact fix_typed Δ
  · rintro _ ⟨n,m,Γ,⟨rfl⟩⟩ _ _ p k Δ σ s _
    have h : substTy σ (Fix.scheme (E := Fix.ops)) = Fix.scheme := by
      unfold Fix.scheme
      rw [parts.subst_all,parts.subst_arr,parts.subst_arr]
      change all (arr (arr (parts.liftSub σ (Fin.last n)) (parts.liftSub σ (Fin.last n)))
        (parts.liftSub σ (Fin.last n))) = _
      simp only [Parts.liftSub,addCases_one,snoc_last]; rfl
    rw [h]
    have e : subst σ s (Fix.fix (E := Fix.ops)) = Fix.fix := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [e]; exact fix_typed Δ
  · rintro _ ⟨n,m,Γ,⟨rfl⟩⟩ _ _; exact .inl trivial

theorem fix_inv {n m} {Γ : Env Fix.ops n m} {A} (h : parts.Has Γ Fix.fix A) : A = Fix.scheme := by
  cases h with
  | apply s _ =>
    rcases s with ⟨r,eq⟩ | ⟨_,_,_,⟨eq⟩⟩
    · cases r <;> obtain ⟨eq⟩ := eq <;> cases eq
    · cases eq; rfl

theorem tapp_fix_inv {n m} {Γ : Env Fix.ops n m} {A T} (h : parts.Has Γ (tapp Fix.fix A) T) :
    T = arr (arr A A) A := by
  obtain ⟨_,rfl,hf⟩ := parts.premises compat.inv h (fun z => z)
  cases congrFun (eq_of_heq (Tree.node.inj (fix_inv hf)).2) ()
  unfold Parts.inst
  rw [parts.subst_arr,parts.subst_arr]
  simp only [substTy, tvar, TwoLevel.subst_tvar, snoc_last]

private theorem ready : parts.Cases (parts.Ready (.start WithFix)) := by
  rintro _ ⟨n,m,Γ,⟨rfl⟩⟩ _ _
  cases n <;> cases m <;> try trivial
  let V (e : Closed Fix.ops) (T : Ty Fix.ops 0) :=
    parts.Has Γ e T ∧ (e = Fix.fix ∨ ∃ A, e = tapp Fix.fix A)
  refine Or.inl ⟨V,⟨fix_typed Γ,.inl rfl⟩,?_⟩
  rintro x T ⟨ty,h⟩
  constructor
  · exact .apply (.inr ⟨h⟩) (fun i => nomatch i)
  · intro y U op
    cases op with
    | apply =>
      rcases h with rfl | ⟨A,rfl⟩
      · cases (Tree.node.inj (fix_inv ty)).1
      · exact .inr ⟨_,.root (.inr (.unfoldFix A _))⟩
    | inst A =>
      rcases h with rfl | ⟨_,rfl⟩
      · exact .inl ⟨parts.tappTy ty A,.inr ⟨A,rfl⟩⟩
      · cases (Tree.node.inj (tapp_fix_inv ty)).1

theorem guarantees : Progress WithFix ∧ Preservation WithFix := by
  refine parts.compose compat ready ?_ (fun {_ _} f => nomatch f)
  intro i c d root
  cases root with
  | unfoldFix A f =>
    intro T h
    obtain ⟨_,fn,arg⟩ := parts.premises compat.inv h (fun z => z)
    have eq := eq_of_heq (Tree.node.inj (tapp_fix_inv fn)).2
    cases congrFun eq true
    cases congrFun eq false
    exact parts.appTy arg h

theorem progress : Progress WithFix := guarantees.1
theorem preservation : Preservation WithFix := guarantees.2
theorem soundness : Soundness WithFix := soundness_of WithFix progress preservation

end Languages.SystemF.WithFix
