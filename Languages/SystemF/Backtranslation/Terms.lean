import Languages.SystemF.Backtranslation.Types
import Languages.SystemF.Observation.NoStrict
import Languages.SystemF.Observation.Unit

/-! Translate public operations to closed old terms, obtaining typed old terms and their erasure
correspondence together. Strict updates need no translation. For Corollary 4 both context
applications map to the same erased term. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding ST.Erased
local notation "ι" => Signature.extendRight ST.ops
local notation "ap" => Untyped.app

abbrev Primitives := ∀ p : ST.Prim, p ≠ .modifySTRef' →
  {q : Closed Fix.ops // OK WithFix () q (backTy (ST.scheme p))}

inductive Back (ops : Primitives) : ∀ {m}, Term m → Term m → Prop where
  | var {m} (i : Fin m) : Back ops (Untyped.var i) (Untyped.var i)
  | lam {m} {b d : Term (m+1)} : Back ops b d → Back ops (Untyped.lam b) (Untyped.lam d)
  | app {m} {f x g y : Term m} : Back ops f g → Back ops x y → Back ops (ap f x) (ap g y)
  | fix {m} : Back ops (m := m) Fix.erased Fix.erased
  | prim {m} (p) (h : p ≠ ST.Prim.modifySTRef') :
      Back ops (op p) (lift m (WithFix.erase (ops p h).val))

variable {ops : Primitives} {n m k : Nat}

private theorem Back.parallel : Untyped.Parallel (Back ops) := by
  intro P point up m k x y σ τ h s
  induction h generalizing k with
  | var i => exact point s i
  | lam _ ih => rw [Untyped.subst_lam,Untyped.subst_lam]; exact .lam (ih (up s))
  | app _ _ f a => rw [subst_app,subst_app]; exact .app (f s) (a s)
  | fix => rw [sub_fix,sub_fix]; exact .fix
  | prim p h => rw [subst_op,sub_lift]; exact .prim p h

theorem Back.substitute {x y : Term m} (h : Back ops x y) {σ τ : Fin m → Term k}
    (s : ∀ i, Back ops (σ i) (τ i)) :
    Back ops (Untyped.subst σ x) (Untyped.subst τ y) :=
  parallel.substitute (fun i => .var i) h s

theorem Back.old {Γ : Env Fix.ops n m} {e A} (t : WithFix.parts.Has Γ e A) :
    Back ops (WithFix.erase e) (WithFix.erase e) := by
  refine WithFix.parts.induct (P := fun _ x _ => Back ops (WithFix.erase x) (WithFix.erase x))
    ?_ ?_ ?_ ?_ ?_ ?_ t
  · rintro _ ⟨_,_,_,⟨rfl⟩⟩ _ _; exact .fix
  · exact fun _ i => .var i
  · exact fun _ _ _ _ t => .lam t
  · exact fun _ _ _ _ _ _ f a => .app f a
  · exact fun _ _ _ t => t
  · exact fun _ _ _ _ t => t

theorem back_typed (ops : Primitives) {Γ : Env source n m} {e A}
    (t : publicParts.Has Γ e A) (h : NoStrict e) :
    ∃ q, WithFix.parts.Has (backTy ∘ Γ) q (backTy A) ∧ Back ops (compile e) (WithFix.erase q) := by
  revert h
  refine publicParts.induct (P := fun Γ e A => NoStrict e →
    ∃ q, WithFix.parts.Has (backTy ∘ Γ) q (backTy A) ∧ Back ops (compile e) (WithFix.erase q))
    ?_ ?_ ?_ ?_ ?_ ?_ t
  · rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,p,⟨rfl⟩⟩) _ _ ok
    · refine ⟨Fix.fix,?_,.fix⟩
      exact WithFix.fix_typed _
    · have tp := (ops p ok).property
      have u := WithFix.parts.subst_has WithFix.compat.ren WithFix.compat.sub tp
        (backTy ∘ Γ) (fun i => tvar (Fin.elim0 i)) Fin.elim0 (fun i => nomatch i)
      rw [← WithFix.parts.subst_rename Fin.elim0 tvar,WithFix.parts.subst_id] at u
      dsimp only
      rw [backTy_rename]
      refine ⟨_,u,?_⟩
      rw [WithFix.erase_closed]
      exact .prim p ok
  · intro _ _ Γ i _; exact ⟨_,WithFix.parts.varTy (backTy ∘ Γ) i,.var i⟩
  · intro n m Γ A b B ih ok
    obtain ⟨d,t,u⟩ := ih (ok false)
    have eq : backTy ∘ snoc Γ A = snoc (backTy ∘ Γ) (backTy A) := by
      funext i; cases i using Fin.lastCases <;> simp only [Function.comp_apply,snoc_castSucc,snoc_last]
    rw [eq] at t
    exact ⟨_,WithFix.parts.lamTy t,.lam u⟩
  · intro _ _ _ _ _ _ _ _ ih ix ok
    obtain ⟨_,tf,f⟩ := ih (ok true)
    obtain ⟨_,tx,x⟩ := ix (ok false)
    rw [backTy_arr] at tf
    exact ⟨_,WithFix.parts.appTy tf tx,.app f x⟩
  · intro n m Γ b C ih ok
    obtain ⟨_,t,u⟩ := ih (ok ())
    have eq : backTy ∘ publicParts.weaken Γ = WithFix.parts.weaken (backTy ∘ Γ) :=
      funext fun i => backTy_rename Fin.castSucc (Γ i)
    rw [eq] at t
    exact ⟨_,WithFix.parts.tabsTy t,u⟩
  · intro n m Γ f B C ih ok
    obtain ⟨_,t,u⟩ := ih (ok true)
    have eq : backTy ∘ snoc tvar B = snoc tvar (backTy B) := by
      funext i; cases i using Fin.lastCases <;>
        simp only [Function.comp_apply,snoc_castSucc,snoc_last,backTy_var]
    unfold Parts.inst
    rw [backTy_subst,eq]
    exact ⟨_,WithFix.parts.tappTy (C := backTy C) t (backTy B),u⟩

/-- Remaining evaluation condition of §8.4. Compare only convergence of a single computation at
closed unit type. -/
def Adequate (ops : Primitives) :=
  ∀ {x y : Expr}, OK WithST .eval (0,x) ST.unitTy → Back ops x y →
    (Converges 0 x ↔ Converges 0 y)

theorem definability_of_translation (h : Adequate ops) : OldDefinability := by
  intro A p t ok
  obtain ⟨q,tq,b⟩ := back_typed ops (source_iff.mp t) ok
  rw [backTy_embed,show backTy ∘ (Fin.elim0 : Env source 0 0) = Fin.elim0
    from funext fun i => nomatch i] at tq
  refine ⟨q,tq,?_⟩
  intro C c u
  obtain ⟨_,_,k⟩ := back_typed ops c u
  rw [compile_subst,compile_subst]
  exact (h (in_context t c) (k.substitute (σ := fun _ => compile p)
    (τ := fun _ => WithFix.erase q) (fun _ => b))).trans
    (h (in_context (embed_typed tq) c) (k.substitute (σ := fun _ => WithFix.erase q)
      (τ := fun _ => WithFix.erase q) (fun _ => .old tq))).symm

end Languages.SystemF.WithST.NoStrict
