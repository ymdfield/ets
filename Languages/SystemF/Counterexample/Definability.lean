import Languages.SystemF.Counterexample.OldDemand
import Languages.SystemF.Counterexample.Strict

/-! Counterexample to Corollary 4. `Λα. λx:α. caseUnit (probe x) (λy:α. y)` demands evaluation of
`x` without inspecting a value of `α`. At unit type it demands both arguments, violating
`Old.one_survives`. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST ST.Erased
local notation "ι" => Signature.extendRight ST.ops
local notation "ap" => Untyped.app
local notation "one" => Erased.op ST.Prim.unitVal
local notation "Steps" => WithST.dyn.Steps

namespace Strict

def selector : Ty Fix.ops 0 := all (arr (tvar 0) (arr (tvar 0) (tvar 0)))

def strictSecond : Closed source :=
  let a := tvar (E := source) (n := 1) 0
  tabs (lam a (ST.caseUnit (arr a a) (probe a) (lam a (var 1))))

private theorem selector_eq :
    ι selector = all (arr (tvar 0) (arr (tvar 0) (tvar 0))) := by
  change all (ι (arr _ _)) = _
  rw [Parts.extend_arr,Parts.extend_arr]
  simp only [tvar,TwoLevel.tvar,Signature.extendRight_var]

theorem typed_second : Typed strictSecond (ι selector) := by
  rw [selector_eq]
  let a := tvar (E := source) (n := 1) 0
  let Γ := snoc (publicParts.weaken (Fin.elim0 : Env source 0 0)) a
  have c := Public.prim Γ .caseUnit
  rw [scheme] at c
  have f := publicParts.specialize c (arr a a)
  simp only [publicParts.subst_arr,Public.subUnit] at f
  have b := publicParts.appTy (publicParts.appTy f (typed_probe Γ (B := a) rfl))
    (publicParts.lamTy (publicParts.varTy (snoc Γ a) 1))
  exact source_iff.mpr (publicParts.tabsTy (publicParts.lamTy b))

private theorem start (x y : Expr) :
    Steps .eval (0,ap (ap (compile strictSecond) x) y)
      (0,ap (Erased.caseUnit (test x) identity) y) := by
  let b : Erased.Term 1 := ap (ap (Erased.op .caseUnit) (compile (probe (n := 0) unitTy)))
    (Untyped.lam (Untyped.var 1))
  have s := Local.beta 0 b x
  simp only [b,subst_app,subst_op,compile_probe,Untyped.subst_lam] at s
  exact .cons (.under (D := WithST.dyn) (i := .eval) (Demand.functionFrame y) s) .refl

private theorem second (y : Expr) :
    Converges 0 (ap (ap (compile strictSecond) one) y) ↔ Converges 1 y := by
  have t := (succeeds (x := one) .refl rfl).under (D := WithST.dyn) (j := .eval)
    (.inr (.unitScrutinee identity))
  have k : Steps .eval (0,Erased.caseUnit (test one) identity) (1,identity) :=
    t.trans (.cons (.root (.inr (.unitCase _ _))) .refl)
  exact converges_iff ((start one y).trans ((k.under (Demand.functionFrame y)).trans
    (.cons (Local.beta 1 (Untyped.var 0) y) .refl)))

private theorem first_fails : ¬ Converges 0 (ap (ap (compile strictSecond) bot) one) := by
  obtain ⟨_,s,c⟩ := blocked
  have t := s.under (D := WithST.dyn) (j := .eval) (.inr (.unitScrutinee identity))
  have u := c.under (D := WithST.dyn) (j := .eval) (.inr (.unitScrutinee identity))
  rw [converges_iff ((start bot one).trans (t.under (Demand.functionFrame one)))]
  exact diverges (u.under (Demand.functionFrame one))

private def Argument (x : Expr) :=
  ∃ a : Tm source 0 1, publicParts.Has (fun _ => ι selector) a unitTy ∧
    ∀ e : Expr, Untyped.subst (fun _ => e) (compile a) = x

private theorem arg_unit : Argument one := by
  have t := Public.prim (fun _ : Fin 1 => ι selector) .unitVal
  rw [scheme,Public.subUnit] at t
  exact ⟨_,t,fun e => subst_op (fun _ : Fin 1 => e) .unitVal⟩

private theorem arg_bot : Argument bot := by
  let Γ : Env source 0 1 := fun _ => ι selector
  have f : publicParts.Has Γ Fix.fix Fix.scheme :=
    .apply (.inr (.inl ⟨_,_,_,⟨rfl⟩⟩)) (fun i => nomatch i)
  have t := publicParts.tappTy f unitTy
  unfold Parts.inst at t
  rw [publicParts.subst_arr,publicParts.subst_arr] at t
  refine ⟨_,publicParts.appTy t (publicParts.lamTy (publicParts.varTy (snoc Γ unitTy) 1)),?_⟩
  intro e
  change Untyped.subst (fun _ : Fin 1 => e) (ap Fix.erased (Untyped.lam (Untyped.var 1))) = _
  rw [subst_app,Untyped.subst_lam,sub_fix]; rfl

private theorem observe {p q x y} (h : Contextual (ι selector) p q)
    (a : Argument x) (b : Argument y) :
    Converges 0 (ap (ap (compile p) x) y) ↔ Converges 0 (ap (ap (compile q) x) y) := by
  obtain ⟨u,hu,su⟩ := a
  obtain ⟨v,hv,sv⟩ := b
  have f := publicParts.varTy (fun _ : Fin 1 => ι selector) 0
  rw [selector_eq] at f
  have t := publicParts.tappTy f unitTy
  unfold Parts.inst at t
  rw [publicParts.subst_arr,publicParts.subst_arr] at t
  rw [← selector_eq] at t
  have k := h _ (publicParts.appTy (publicParts.appTy t hu) hv)
  have eq : compile (app (app (tapp (var 0) unitTy) u) v) =
      ap (ap (Untyped.var 0) (compile u)) (compile v) := rfl
  simp only [eq,subst_app,su,sv] at k
  exact k

theorem separates {q} (t : OK WithFix () q selector) :
    ¬ Contextual (ι selector) strictSecond (ι q) := by
  intro h
  have c := (observe h arg_unit arg_unit).mp
    ((second one).mpr ⟨_,.refl,Demand.value_final rfl⟩)
  rcases Old.one_survives t bot c with a | b
  · exact first_fails ((observe h arg_bot arg_unit).mpr a)
  · exact diverges (cycles 1) ((second bot).mp ((observe h arg_unit arg_bot).mpr b))

end Strict

theorem not_oldDefinability : ¬ OldDefinability := by
  intro h
  obtain ⟨_,t,e⟩ := h _ _ Strict.typed_second
  exact Strict.separates t e

end Languages.SystemF.WithST
