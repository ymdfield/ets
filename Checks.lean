import Checks.Binding
import Checks.Composition
import Languages
import ExtensibleTypeSystem.Commands

#guard_msgs (drop info) in
#check_language Languages.Counter.WithPause
#guard_msgs (drop info) in
#check_language Languages.STLC.Base
#guard_msgs (drop info) in
#check_language Languages.SystemF.Base
#guard_msgs (drop info) in
#check_language Languages.SystemF.WithFix
#guard_msgs (drop info) in
#check_language Languages.SystemF.WithST
#guard_msgs (drop info) in
#check_language Languages.SystemFC.Base

namespace Checks
open Languages.SystemF

-- Eliminate both local computations in the same public context, allowing nonvalues at initialization and on writes.
example {A u v} (hu : WithST.Typed u A) (hv : WithST.Typed v A) :
    WithST.Contextual A (WithST.Public.runWriteRead A u (WithST.Public.runPure A v)) v := by
  intro C h
  exact (WithST.run_write_read_equiv hu (WithST.Public.typed_runPure hv) C h).trans
    (WithST.run_pure_equiv hv C h)

example : ¬ WithST.ContextualPreservation := WithST.not_contextualPreservation
example : ¬ WithST.OldDefinability := WithST.not_oldDefinability

open WithST.NoStrict in
example : ContextualPreservation := contextualPreservation

open WithST.NoStrict in
example : OldDefinability := oldDefinability

open WithST in
example {n} (A : Ty source n) : ¬ NoStrict (Strict.probe A) :=
  fun h => h false () false false true true true true rfl

open WithST in
example : ¬ NoStrict Strict.strictSecond :=
  fun h => h () false true false false () false false true true true true rfl

open WithST in
example : NoStrict (ST.op (E := source) (n := 0) (m := 0) .modifySTRef) :=
  .prim (by intro h; cases h)

open WithST in
example : NoStrict (ST.op (E := source) (n := 0) (m := 0) .eqSTRef) :=
  .prim (by intro h; cases h)
end Checks

namespace Checks.SystemFC
open Languages.SystemFC

example : WithST.soundnessGoal := WithST.soundness

example {g A u v} (wf : WithST.PreservationReq g) (good : WithST.ProgressReq g)
    (hu : WithST.Typed g u A) (hv : WithST.Typed g v A) :
    WithST.Contextual g A (WithST.Public.runWriteRead A u (WithST.Public.runPure A v)) v := by
  intro C h
  exact (WithST.run_write_read_equiv wf good hu (WithST.Public.pureTyped wf hv) C h).trans
    (WithST.run_pure_equiv wf good hv C h)

end Checks.SystemFC
