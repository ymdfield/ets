import Languages.SystemF.Observation.Unit
import Languages.SystemF.Observation.NoStrict

/-! Closing observation context `C` as `λx. caseUnit (C[x]) (Λα. λy:α. y)` gives it the old
type `A → U` as its public type. Use the Corollary 4 witness at this type in an old observation context. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding ST.Erased
local notation "ι" => Signature.extendRight ST.ops
local notation "ap" => Untyped.app
local notation "one" => op ST.Prim.unitVal
local notation "I" => Untyped.lam (Untyped.var (E := target) (m := 1) 0)
local notation "Step" => WithST.dyn.Step Mode.eval

private def force (x : Expr) := ap (caseUnit x I) one

private theorem force_inv {z : State} (h : WithST.dyn.Converges .eval z) :
    ∀ n e, z = (n,force e) → Converges n e := by
  refine Dynamics.Converges.induct (D := WithST.dyn) (i := .eval)
    (P := fun z => ∀ n e, z = (n,force e) → Converges n e) step_unique
    (fun v s => Demand.halt_of_ready (i := .eval) (Demand.final_value v) ⟨_,s⟩) ?_ ?_ h
  · rintro _ v n e rfl
    exact Bool.noConfusion (show false = true from Demand.final_value v)
  · rintro _ y s ih n e rfl
    cases he : Demand.value e with
    | true => exact ⟨_,.refl,Demand.value_final he⟩
    | false =>
      obtain ⟨_,t,rfl⟩ := Demand.invert (x := (n,caseUnit e I)) (i := .eval) (j := .eval)
        (Demand.functionFrame one) (Demand.tick_of_step s) rfl
      obtain ⟨⟨m,x⟩,u,rfl⟩ := Demand.invert (x := (n,e)) (i := .eval) (j := .eval)
        (.inr (.unitScrutinee I)) t he
      obtain ⟨z,l,v⟩ := ih _ .refl m x rfl
      exact ⟨z,.cons u.step l,v⟩

theorem unit_result {k v} (h : OK WithST .eval (k,v) ST.unitTy)
    (hv : Demand.value v = true) : v = one := by
  obtain ⟨_,e,rfl,t⟩ := eval_ok.mp h
  have eq : Signature.extendRight ST.Runtime.ops (ST.unitTy (E := source) (n := 0)) =
      ST.unitTy := by apply congrArg (Tree.node _); funext i; cases i
  rw [eq] at t
  have id : Untyped.subst Untyped.var (erase e) = erase e :=
    TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (erase e)
  have u := canonical_unit (δ := Untyped.var) (fun i => nomatch i)
    (by rw [id]; exact hv) t
  rw [id] at u
  exact u

private theorem force_iff {x : Expr} (h : OK WithST .eval (0,x) ST.unitTy) :
    Converges 0 (force x) ↔ Converges 0 x := by
  refine ⟨fun c => force_inv c 0 x rfl,?_⟩
  rintro ⟨⟨k,v⟩,s,hv⟩
  have u := unit_result (soundnessAt .eval _ _ _ h s).1 (Demand.final_value hv)
  rw [u] at s
  have a := s.under (D := WithST.dyn) (j := .eval) (.inr (.unitScrutinee I))
  have b : Step (k,caseUnit one I) (k,I) := .root (.inr (.unitCase _ _))
  have l := (a.trans (.cons b .refl)).under (Demand.functionFrame one)
  exact ⟨_,l.trans (.cons (Local.beta k (Untyped.var 0) one) .refl),Demand.value_final rfl⟩

private theorem typeU : ι WithFix.U = all (arr (tvar 0) (tvar 0)) := by
  change all (ι (arr _ _)) = _
  simp only [Parts.extend_arr,tvar,TwoLevel.tvar,Signature.extendRight_var]

private def abstractCtx (A : Ty Fix.ops 0) (C : Tm source 0 1) : Closed source :=
  lam (ι A) (ST.caseUnit (ι WithFix.U) C (tabs (lam (tvar 0) (var 1))))

private theorem abstract_typed {A C} (t : publicParts.Has (fun _ : Fin 1 => ι A) C ST.unitTy) :
    Typed (abstractCtx A C) (ι (arr A WithFix.U)) := by
  let Γ := snoc (Fin.elim0 : Env source 0 0) (ι A)
  have eq : (fun _ : Fin 1 => ι A) = Γ := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  rw [eq] at t
  have unit : publicParts.Has Γ (tabs (lam (tvar 0) (var 1))) (ι WithFix.U) := by
    rw [typeU]
    exact publicParts.tabsTy (publicParts.lamTy
      (publicParts.varTy (snoc (publicParts.weaken Γ) (tvar 0)) 1))
  have a := Public.prim Γ .caseUnit
  rw [ST.scheme] at a
  have b := publicParts.specialize a (ι WithFix.U)
  simp only [publicParts.subst_arr,Public.subUnit] at b
  rw [Parts.extend_arr]
  exact source_iff.mpr (publicParts.lamTy (publicParts.appTy (publicParts.appTy b t) unit))

private theorem abstract_ok {C : Tm source 0 1} (h : NoStrict C) (A) :
    NoStrict (abstractCtx A C) := by
  intro i; cases i
  · intro j; cases j
    · intro d; cases d; intro j; cases j
      · exact fun j => nomatch j
      · exact ty _
    · intro d; cases d
      · exact h
      · intro j; cases j
        · exact ty _
        · intro eq; cases eq
  · exact embed _

private theorem abstract_iff {A C e}
    (t : publicParts.Has (fun _ : Fin 1 => ι A) C ST.unitTy) (he : OK WithFix () e A) :
    Converges 0 (ap (ap (compile (abstractCtx A C)) (WithFix.erase e)) one) ↔
      Converges 0 (compile (SystemF.subst tvar (fun _ => ι e) C)) := by
  rw [compile_subst]
  let b : Term 1 := ap (ap (op .caseUnit) (compile C)) (Untyped.lam (Untyped.var 1))
  have s := Local.beta 0 b (WithFix.erase e)
  simp only [b,subst_app,subst_op,Untyped.subst_lam] at s
  exact (converges_iff (.cons (.under (D := WithST.dyn) (i := .eval)
    (Demand.functionFrame one) s) .refl)).trans (force_iff (in_context (embed_typed he) t))

private def weak (e : Closed Fix.ops) : Tm Fix.ops 0 1 := SystemF.subst tvar Fin.elim0 e

private theorem weak_typed {A : Ty Fix.ops 0} {e : Closed Fix.ops} (h : OK WithFix () e A) (B : Ty Fix.ops 0) :
    WithFix.parts.Has (fun _ => B) (weak e) A := by
  have t := WithFix.parts.subst_has WithFix.compat.ren WithFix.compat.sub h
    (fun _ : Fin 1 => B) tvar Fin.elim0 (fun i => nomatch i)
  rw [WithFix.parts.subst_id] at t
  exact t

private theorem weak_sub (e : Closed Fix.ops) (x : Expr) :
    Untyped.subst (fun _ => x) (WithFix.erase (weak e)) = WithFix.erase e := by
  unfold weak
  rw [WithFix.erase_closed,sub_lift,lift_zero]

private def test (e : Closed Fix.ops) : Tm source 0 1 :=
  app (tapp (app (var 0) (ι (weak e))) ST.unitTy) ST.unitVal

private theorem test_typed {A : Ty Fix.ops 0} {e : Closed Fix.ops} (h : OK WithFix () e A) :
    publicParts.Has (fun _ => ι (arr A WithFix.U)) (test e) ST.unitTy := by
  let Γ : Env source 0 1 := fun _ => ι (arr A WithFix.U)
  have f := publicParts.varTy Γ 0
  change publicParts.Has Γ (var 0) (ι (arr A WithFix.U)) at f
  rw [Parts.extend_arr] at f
  have b := publicParts.appTy f (embed_has (weak_typed h (arr A WithFix.U)))
  rw [typeU] at b
  have a := publicParts.tappTy b ST.unitTy
  unfold Parts.inst at a
  rw [publicParts.subst_arr] at a
  have u := Public.prim Γ .unitVal
  rw [ST.scheme,Public.subUnit] at u
  exact publicParts.appTy a u

private theorem test_ok (e : Closed Fix.ops) : NoStrict (test e) := by
  intro i; cases i
  · intro eq; cases eq
  · intro j; cases j
    · exact ty _
    · intro k; cases k
      · exact embed _
      · exact fun j => nomatch j

private theorem test_eq (e : Closed Fix.ops) (p : Closed source) :
    compile (SystemF.subst tvar (fun _ => p) (test e)) =
      ap (ap (compile p) (WithFix.erase e)) one := by
  rw [compile_subst]
  change Untyped.subst (fun _ : Fin 1 => compile p)
    (ap (ap (Untyped.var 0) (WithFix.erase (weak e))) one) = _
  rw [subst_app,subst_app,subst_op,weak_sub]; rfl

private theorem compare {A C q}
    (c : publicParts.Has (fun _ : Fin 1 => ι A) C ST.unitTy)
    (eq : Contextual (ι (arr A WithFix.U)) (abstractCtx A C) (ι q))
    {e : Closed Fix.ops} (h : OK WithFix () e A) :
    Converges 0 (compile (SystemF.subst tvar (fun _ => ι e) C)) ↔
    Converges 0 (ap (ap (WithFix.erase q) (WithFix.erase e)) one) := by
  have a := eq _ (test_typed h) (test_ok e)
  rw [test_eq,test_eq] at a
  exact (abstract_iff c h).symm.trans a

/-- Existence of old terms at `A → U` alone in Corollary 4 implies Theorem 3 for every old type
`A`. -/
theorem preservation_of_definability (definable : OldDefinability) : ContextualPreservation := by
  intro A e f he hf h C c ok
  obtain ⟨q,t,eq⟩ := definable _ _ (abstract_typed c) (abstract_ok ok A)
  have k := WithFix.parts.appTy (weak_typed t A)
    (WithFix.parts.varTy (fun _ : Fin 1 => A) 0)
  have a := WithFix.observe_context k he hf h
  simp only [WithFix.erase_app,WithFix.erase_var,subst_app,weak_sub] at a
  exact (compare c eq he).trans (a.trans (compare c eq hf).symm)

end Languages.SystemF.WithST.NoStrict
