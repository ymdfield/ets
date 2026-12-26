import Languages.SystemFC.LocalState.Observation.Replay

/-! Theorem 2, paper proof §§3.4–3.5. Observe after substitution into public syntax, asking only
whether some finite execution reaches a final form. Neither the initial nor the written term
need converge. For segment results see `Erased.noninterference`, `Erased.replay`,
`typed_replay`, `replace_heap`, `replay_under` and `suspended_heap` for both evaluations. For
reserved IDs see `supply_independent`. Typed segments preserve step counts when replaying a
derivation inside a specified hole. -/
namespace Languages.SystemFC.WithST

def Contextual (g : WithPrelude source) (A : Ty source 0) (x y : Closed) :=
  ∀ C, Observes g A C → (Terminates g (plug C x) ↔ Terminates g (plug C y))

variable {g : WithPrelude source} (wf : PreservationReq g) (good : ProgressReq g)
  {A : Ty source 0} {u v : Closed}
include wf good

private theorem contextual_of_erasure (a : Typed g u A) (b : Typed g v A)
    (eq : ∀ C, Erased.observe C u 0 ↔ Erased.observe C v 0) : Contextual g A u v := by
  intro C h
  exact (convergence wf good (plugTyped h a)).trans
    ((eq C).trans (convergence wf good (plugTyped h b)).symm)

theorem run_pure_equiv (hu : Typed g u A) : Contextual g A (Public.runPure A u) u :=
  contextual_of_erasure wf good (Public.pureTyped wf hu) hu
    (fun C => Erased.observe_pure C A u 0 0)

theorem run_write_read_equiv (hu : Typed g u A) (hv : Typed g v A) :
    Contextual g A (Public.runWriteRead A u v) v :=
  contextual_of_erasure wf good (Public.writeReadTyped wf hu hv) hv
    (fun C => Erased.observe_write_read C A u v 0 0)

end Languages.SystemFC.WithST
