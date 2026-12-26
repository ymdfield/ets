import ExtensibleTypeSystem.Libraries.Projection
import Languages.SystemFC.LocalState.Projection.Step
import Languages.SystemFC.LocalState.Observation.PublicTyping

/-! 開始判断の健全性から有限接頭列と収束の対応を導く。
消去後の有限列には管理歩が含まれないので、復元した列の長さは指定しない。 -/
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

/-- 紙面 §3.3。予約した番号には深さ0の空の終了済み宣言を与える。 -/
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
