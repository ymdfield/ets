import Languages.SystemFC.LocalState.Simulation.Reflection

/-! Observe convergence of ordinary evaluation. Contexts include all erasures of public syntax.
The hole is a term variable that may occur under lambdas or branches and in multiple places. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Fresh Languages.SystemFC.WithST.Erased
namespace Erased
open Term

abbrev State := Config .eval
def Converges (n : Nat) (x : Expr) := dyn.Converges .eval (n,x)

private theorem stop {x y : State} (v : dyn.Final .eval x) (s : dyn.Step .eval x y) :
    False := pending s (final_iff.mp v)

private theorem evalStep : Simulation dyn supply term weight (fun W => Rel W) .eval :=
  fun s ok t => simulate s ok t

private theorem normal_final {x : dyn.Config .eval}
    (p : Normal .eval x) (h : dyn.Converges .eval x) : Ready .eval x := by
  obtain ⟨_,steps,v⟩ := h
  cases steps with
  | refl => exact final_iff.mp v
  | cons s _ => exact (p s).elim

theorem convergence {n m : Nat} {x y : Expr} (r : Rel Fresh.empty x y) :
    Converges n x ↔ Converges m y := by
  constructor
  · exact evalStep.forward step_unique stop
      (fun v t => final_iff.mpr (t.value (final_iff.mp v))) valid_empty r
  · refine evalStep.backward step_unique stop ?_ valid_empty r
    rintro ⟨k,e⟩ ⟨l,f⟩ W _ h ok t
    by_cases p : ∃ z, dyn.Step .eval (k,e) z
    · exact .inr p
    · have stuck : Normal .eval (k,e) := fun _ s => p ⟨_,s⟩
      exact .inl (final_iff.mpr (stuck.value t (normal_final (stuck.reflect ok t) h)))

def Contextual (x y : Expr) := ∀ C : Term 1, Public C →
  ∀ n m, Converges n (C.subst (fun _ => x)) ↔ Converges m (C.subst (fun _ => y))

theorem local_equiv {p y : Expr} (t : LocalResult p y) :
    Contextual (.app (.prim .runST) p) y := by
  intro C c n m
  apply convergence
  exact (Rel.refl c).subst (fun _ => .skip t)

def runPure (u : Expr) : Expr := .app (.prim .runST) (ret u)
def writeRead (u v : Expr) : Expr :=
  bindM (.app (.prim .newSTRef) u) (.lam (bindM (write (.var 0) (lift 1 v))
    (.lam (.app (.prim .readSTRef) (.var 0)))))
def runWriteRead (u v : Expr) : Expr := .app (.prim .runST) (writeRead u v)

theorem run_pure_equiv {u : Expr} (hu : Public u) : Contextual (runPure u) u := by
  apply local_equiv
  exact ⟨hu,by simp only [weight,ret]; omega,fun _ => .cons (.root Root.exit) .refl⟩

private theorem ordinary {n r h x y} (s : Root .eval (n,x) (n,y)) :
    dyn.Step (.exec r) (n,h,x) (n,h,y) :=
  .under (D := dyn) (i := .eval) (Frame.ordinary h) (.root s)

private theorem first {n r h g x y} (k : Expr) (s : dyn.Step (.exec r) (n,h,x) (n,g,y)) :
    dyn.Step (.exec r) (n,h,bindM x k) (n,g,bindM y k) :=
  .under (D := dyn) (i := .exec r) (Frame.underBind k) s

private theorem writeRead_steps (u v : Expr) (r n : Nat) :
    ∃ h, dyn.Steps (.exec r) (n,empty,writeRead u v) (n,h,ret v) := by
  let cell := allocate empty u
  let h := update cell (0 : Fin 1) v
  refine ⟨h,.cons (first _ (.root (Root.newRef (h := empty) (x := u))))
    (.cons (.root Root.bindPure) (.cons (ordinary Root.beta) ?_))⟩
  simp only [bindM,write,Term.subst,subst_lift,lift_zero]
  refine .cons (first _ (ordinary Root.writeRef))
    (.cons (first _ (first _ (.root (Root.set cell (0 : Fin 1))))) ?_)
  refine .cons (first _ (.root Root.bindPure)) (.cons (first _ (ordinary Root.beta)) ?_)
  refine .cons (.root Root.bindPure) (.cons (ordinary Root.beta) ?_)
  exact .cons (ordinary Root.read) (.cons (.root (Root.get h (0 : Fin 1))) .refl)

theorem run_write_read_equiv (u : Expr) {v : Expr} (hv : Public v) :
    Contextual (runWriteRead u v) v := by
  apply local_equiv
  refine ⟨hv,?_,?_⟩
  · simp only [weight,writeRead,bindM,write,lift_eq,weight_rename]
    omega
  · intro n
    obtain ⟨h,s⟩ := writeRead_steps u v n (n+1)
    have l : dyn.Steps .eval (n+1,.run n empty.2 (writeRead u v)) (n+1,.run n h.2 (ret v)) :=
      s.under (D := dyn) (j := .eval) (Frame.underRun n)
    exact l.trans (.cons (.root Root.exit) .refl)

/-- Convergence of an erased public term is independent of the number of reserved regions. -/
theorem supply_independent (e : Tm source 0 0 0) (n m : Nat) :
    Converges n (compile e) ↔ Converges m (compile e) :=
  convergence (.refl (public_compile e))

end Erased
end Languages.SystemFC.WithST
