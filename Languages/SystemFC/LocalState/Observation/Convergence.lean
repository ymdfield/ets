import ExtensibleTypeSystem.Libraries.Projection
import Languages.SystemFC.LocalState.Projection.Step
import Languages.SystemFC.LocalState.Observation.PublicTyping

/-! Derive correspondence of finite prefixes and convergence from initial-judgment soundness.
Erased sequences omit administrative steps, so leave the reconstructed length unspecified. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.WithST.Erased

variable {g : WithPrelude source} (wf : PreservationReq g) (good : ProgressReq g)
include wf good

theorem projection (A : Ty ops 0) :
    Dynamics.Projection (WithST g).dyn dyn (WithST g).start .eval
      (fun x => OK (WithST g) (WithST g).start x A) view (fun x => (cost x.2).2 0) where
  progress _ h := progress wf good _ A h
  preserve _ _ h s := preservationAtStart wf _ _ A h s
  step _ _ h s := (project_step h s).imp_left fun p => ⟨p.1,p.2.2 0⟩
  final _ f := final_iff.mpr (final_value f)
  unique _ _ _ := step_unique
  stop _ _ f s := pending s (final_iff.mp f)

theorem restore_prefix {A} {x : Machine} {t : State}
    (h : OK (WithST g) (WithST g).start x A) (s : dyn.Steps .eval (view x) t) :
    ∃ y, (WithST g).dyn.Steps (WithST g).start x y ∧ OK (WithST g) (WithST g).start y A ∧
      view y = t :=
  (projection wf good A).lift_steps h s

def Terminates (g : WithPrelude source) (x : Closed) :=
  (WithST g).dyn.Converges (WithST g).start (initial x)

theorem convergence {A} {x : Closed}
    (h : Typed g x A) : Terminates g x ↔ Converges 0 (compile x) :=
  (projection wf good _).converges_iff h

/-- Paper proof §3.3. Give reserved IDs empty retired declarations at depth 0. -/
theorem supply_independent {A} {x : Closed} (h : Typed g x A) (n m : Nat) :
    (WithST g).dyn.Converges (WithST g).start (reserved n,(initial x).2) ↔
    (WithST g).dyn.Converges (WithST g).start (reserved m,(initial x).2) := by
  have eq (l : Nat) : (WithST g).dyn.Converges (WithST g).start (reserved l,(initial x).2) ↔
      Converges l (compile x) := by
    have len : (reserved l).length = l := List.length_replicate
    exact ((projection wf good _).converges_iff (reservedOK l (typed_iff.mp h))).trans
      (iff_of_eq (congrArg (fun k => Converges k (compile x)) len))
  exact (eq n).trans ((Erased.supply_independent x n m).trans (eq m).symm)

end Languages.SystemFC.WithST
