import Languages.SystemFC.LocalState.Erased.Binding
import Languages.SystemFC.LocalState.Simulation.Laws

/-! A public term context has one free term variable. `observe` substitutes in public syntax
before erasing. This observation requires no typing. -/
namespace Languages.SystemFC.WithST
open Languages.SystemFC.ST
abbrev Closed := Tm source 0 0 0
abbrev Context := Tm source 0 0 1

def plug (C : Context) (e : Closed) : Closed := subst Fin.elim0 Fin.elim0 (fun _ => e) C

namespace Public
def weaken (x : Closed) : Tm source 1 0 m := subst Fin.elim0 Fin.elim0 Fin.elim0 x

def runPure (A : Ty source 0) (u : Closed) : Closed :=
  runST A (tabs .star (ret (tvar 0) (renameTy Fin.elim0 A) (weaken u)))

def runWriteRead (A : Ty source 0) (u v : Closed) : Closed :=
  let s := tvar (E := source) (n := 1) 0
  let B := renameTy Fin.elim0 A
  runST A (tabs .star (bindM s (stref s B) B (newSTRef B s (weaken u))
    (lam (stref s B) (bindM s unitTy B (writeSTRef s B (var 0) (weaken v))
      (lam unitTy (readSTRef s B (var 0)))))))
end Public

namespace Erased

theorem compile_weaken (u : Closed) : compile (Public.weaken (m := m) u) = Term.lift m (compile u) := by
  rw [Public.weaken,compile_subst]
  exact Term.subst_lift (m := 0) (compile u) _

theorem compile_pure (A : Ty source 0) (u : Closed) :
    compile (Public.runPure A u) = runPure (compile u) := by
  simp only [Public.runPure,ST.runST,ST.ret,op2,compile_app,compile_tabs,compile_tapp,
    compile_op,compile_weaken,Term.lift_zero]
  rfl

theorem compile_write_read (A : Ty source 0) (u v : Closed) :
    compile (Public.runWriteRead A u v) = runWriteRead (compile u) (compile v) := by
  simp only [Public.runWriteRead,ST.runST,ST.bindM,newSTRef,writeSTRef,readSTRef,op2,
    compile_app,compile_lam,compile_tabs,compile_tapp,compile_op,compile_var,compile_weaken,
    Term.lift_zero]
  rfl

def observe (C : Context) (x : Closed) (n : Nat) := Converges n (compile (plug C x))

theorem observe_pure (C : Context) (A : Ty source 0) (u : Closed) (n m : Nat) :
    observe C (Public.runPure A u) n ↔ observe C u m := by
  simp only [observe,plug,compile_subst,compile_pure]
  exact run_pure_equiv (public_compile u) _ (public_compile C) n m

theorem observe_write_read (C : Context) (A : Ty source 0) (u v : Closed) (n m : Nat) :
    observe C (Public.runWriteRead A u v) n ↔ observe C v m := by
  simp only [observe,plug,compile_subst,compile_write_read]
  exact run_write_read_equiv _ (public_compile v) _ (public_compile C) n m

end Erased
end Languages.SystemFC.WithST
