import Languages.SystemF.Counterexample.Head
import Languages.SystemF.LocalState.Operations

/-! §1 of the paper proof excludes `seq`. The public operation `modifySTRef'` lets us observe
whether a function has a weak head normal form without applying it. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST ST.Erased Local
local notation "ι" => Signature.extendRight ST.ops
local notation "ap" => Untyped.app
local notation "Steps" => WithST.dyn.Steps

namespace Strict
abbrev U (n : Nat) : Ty source n :=
  all (arr (tvar (Fin.last n)) (tvar (Fin.last n)))
abbrev F (n : Nat) := arr (U n) (U n)

def probe {n} (B : Ty source n) : Tm source n 1 :=
  let s := tvar (E := source) (Fin.last n)
  let A := renameTy Fin.castSucc B
  runST unitTy (tabs (ST.bindM s (stref s A) unitTy
    (ST.newSTRef s A (var 0))
    (lam (stref s A) (modifySTRef' s A (var 1) (lam A (var 2))))))

theorem typeU : ι WithFix.U = U 0 := by
  change all (ι (arr _ _)) = _
  rw [Parts.extend_arr]
  simp only [U,tvar,TwoLevel.tvar,Signature.extendRight_var]; rfl

theorem typeF : ι WithFix.F = F 0 := by rw [WithFix.F,Parts.extend_arr,typeU]

theorem typed_probe {n} (Γ : Env source n 1) {B} (eq : Γ 0 = B) :
    publicParts.Has Γ (probe B) unitTy := by
  let A := renameTy Fin.castSucc B
  have x := publicParts.varTy (publicParts.weaken Γ) 0
  simp only [Parts.weaken,eq] at x
  let s := tvar (E := source) (Fin.last n)
  let Δ := snoc (publicParts.weaken Γ) (stref s A)
  have c := Public.prim Δ .modifySTRef'
  rw [scheme] at c
  have g := publicParts.specialize (publicParts.specialize c s) A
  simp only [publicParts.subst_arr,Public.subRef,Public.subST,Public.subUnit] at g
  have put : publicParts.Has Δ (modifySTRef' s A (var 1) (lam A (var 2))) (st s unitTy) :=
    publicParts.appTy (publicParts.appTy g (publicParts.varTy Δ 1))
      (publicParts.lamTy (publicParts.varTy (snoc Δ A) 2))
  have body := Public.bind (Public.new s x) (publicParts.lamTy put)
  apply Public.run
  have e : renameTy Fin.castSucc (unitTy (E := source) (n := n)) = unitTy := by
    apply congrArg (Tree.node _); funext i; cases i
  rw [e]; exact body

def bot : Expr := ap Fix.erased (Untyped.lam (Untyped.var 0))
def delay : Expr := Untyped.lam (ap Fix.erased (Untyped.lam (Untyped.var 1)))
def identity : Expr := Untyped.lam (Untyped.var 0)
def test (x : Expr) := ap (Erased.op .runST) (Erased.bindM (Erased.newSTRef x)
  (Untyped.lam (ap (ap (Erased.op .modifySTRef') (Untyped.var 0))
    (Untyped.lam (Untyped.var 1)))))

theorem compile_probe (B : Ty source 0) (v : Expr) :
    Untyped.subst (fun _ => v) (compile (probe B)) = test v := by
  have eq : compile (probe B) =
    ap (Erased.op .runST) (ap (ap (Erased.op .bind)
      (ap (Erased.op .newSTRef) (Untyped.var 0)))
      (Untyped.lam (ap (ap (Erased.op .modifySTRef') (Untyped.var 1))
        (Untyped.lam (Untyped.var 2))))) := rfl
  simp only [eq,subst_app,subst_op,Untyped.subst_lam]
  rfl

private def put (x : Expr) := Erased.writeSTRef (loc 0 0) (ap identity x)
private def waiting (x : Expr) := Erased.run 0 (cell x) (Erased.seq x (put x))

private theorem demand (x : Expr) : Steps .eval (0,test x) (1,waiting x) := by
  refine .cons (.root (.inr (.enter 0 _))) ?_
  apply Dynamics.Steps.under (D := WithST.dyn) (i := .exec 0) (.inr (.underRun 0))
    (x := (1,empty,Erased.bindM (Erased.newSTRef x)
      (Untyped.lam (ap (ap (Erased.op .modifySTRef') (Untyped.var 0)) (Untyped.lam (Untyped.var 1))))))
    (y := (1,cell x,Erased.seq x (put x)))
  refine (allocate 1 0 x _).trans ?_
  simp only [subst_app,subst_op,Untyped.subst_lam]
  refine .cons (ordinary _ _ (.root (.inr (.modify' 1 (loc 0 0) identity)))) ?_
  let a := ap (Untyped.subst (k := 1) Fin.elim0 identity) (Untyped.var 0)
  let b := Erased.seq a (ap (ap (Erased.op .writeSTRef)
    (Untyped.subst Fin.elim0 (loc (m := 0) 0 0))) a)
  have r := (read 1 0 (cell x) 0).under (D := WithST.dyn) (j := .exec 0)
    (.inr (.underBind 0 (Untyped.lam b)))
  refine r.trans (.cons (.root (.inr (.bindPure 1 0 (cell x) x (Untyped.lam b))))
    (.cons (ordinary _ _ (Local.beta 1 b x)) ?_))
  have sub (a b : Erased.Term 1) : Untyped.subst (fun _ => x) (Erased.seq a b) =
      Erased.seq (Untyped.subst (fun _ => x) a) (Untyped.subst (fun _ => x) b) := by
    apply congrArg (Tree.node _); funext j; cases j <;> erw [TwoLevel.lift_term_zero] <;> rfl
  have eq : Untyped.subst (fun _ => x) a = ap identity x := by
    change Untyped.subst (fun _ : Fin 1 => x) (ap (lift 1 identity) (Untyped.var 0)) = _
    rw [subst_app,sub_lift,lift_zero]; rfl
  rw [show b = Erased.seq a _ from rfl,sub,eq,subst_app,subst_app,subst_op,subst_loc,subst_loc,eq]
  exact .cons (ordinary _ _ (.under (D := WithST.dyn) (i := .eval) (.inr (.seqFirst (put x)))
    (Local.beta 1 (Untyped.var 0) x))) .refl

theorem succeeds {x v} (s : Steps .eval (1,x) (1,v)) (hv : Demand.value v = true) :
    Steps .eval (0,test x) (1,Erased.op .unitVal) := by
  have force := s.under (D := WithST.dyn) (j := .eval) (.inr (.seqFirst (put x)))
  have t : Steps (.exec 0) (1,cell x,Erased.seq x (put x))
      (1,cell (ap identity x),Erased.ret (Erased.op .unitVal)) :=
    (force.under (D := WithST.dyn) (j := .exec 0) (.inr (.ordinary 0 (cell x)))).trans
    (.cons (ordinary _ _ (.root (.inr (.force 1 v _ (Demand.value_final hv)))))
      (write 1 0 x (ap identity x)))
  exact (demand x).trans ((t.under (D := WithST.dyn) (j := .eval) (.inr (.underRun 0))).trans
    (.cons (.root (.inr (.exit _ _ _ _))) .refl))

theorem cycles (n : Nat) : WithST.dyn.Cycles .eval (n,bot) :=
  ⟨_,.root (.inl (.embed (i := ()) (.inr (.unfoldFix n identity)))),
    .cons (Local.beta n (Untyped.var 0) bot) .refl⟩

theorem diverges {n x} (h : WithST.dyn.Cycles .eval (n,x)) : ¬ Converges n x :=
  h.diverges step_unique (fun v t =>
    Demand.halt_of_ready (i := .eval) (Demand.final_value v) ⟨_,t⟩)

theorem blocked : ∃ e, Steps .eval (0,test bot) (1,e) ∧ WithST.dyn.Cycles .eval (1,e) := by
  have c := (cycles 1).under (D := WithST.dyn) (j := .eval) (.inr (.seqFirst (put bot)))
  have d := c.under (D := WithST.dyn) (j := .exec 0) (.inr (.ordinary 0 (cell bot)))
  exact ⟨_,demand bot,d.under (D := WithST.dyn) (j := .eval) (.inr (.underRun 0))⟩

theorem fails : ¬ Converges 0 (test bot) := by
  obtain ⟨_,s,c⟩ := blocked
  rw [converges_iff s]
  exact diverges c

end Strict

/-- A public context using strict update refutes the extension of Theorem 3 to the current API. -/
theorem not_contextualPreservation : ¬ ContextualPreservation := by
  intro h
  have t := h _ _ _ (WithFix.loop_typed _) WithFix.delayed_typed WithFix.head_equiv
  rw [Strict.typeF] at t
  have sep := t (Strict.probe _) (Strict.typed_probe _ rfl)
  rw [Strict.compile_probe,Strict.compile_probe] at sep
  exact Strict.fails (sep.mpr ⟨_,Strict.succeeds (x := Strict.delay) .refl rfl,Demand.value_final rfl⟩)

end Languages.SystemF.WithST
