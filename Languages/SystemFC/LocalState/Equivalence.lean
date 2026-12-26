import Languages.SystemFC.LocalState.Observation.Replay

/-! 定理2、紙面 §3.4〜3.5。観測は公開構文に代入してから行い、終了形への
有限実行の存在だけを問う。初期値と書込み値のいずれにも収束を仮定しない。

区間についての結論は `Erased.noninterference`、`Erased.replay`、`typed_replay`、
`replace_heap`、`replay_under`、両評価の `suspended_heap`、予約番号についての
結論は `supply_independent` を参照。型付きの区間で歩数を保つのは、指定した
穴の内側の導出を再現する場合である。 -/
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
