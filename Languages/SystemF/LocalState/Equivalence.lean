import Languages.SystemF.LocalState.RegionStep
import Languages.SystemF.LocalState.Noninterference

/-! §§5.1–5.2. For forward convergence use the finite left sequence; for the converse use the
finite right sequence and left term size. Theorem 1 supplies a left step in the converse
direction. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding ETS.Fresh ST.Erased
local notation "Done" => WithST.dyn.Converges Mode.eval
local notation "Step" => WithST.dyn.Step Mode.eval
local notation "Final" => WithST.dyn.Final Mode.eval

namespace Region
variable {x y : State}

private theorem stop {x y : State} (h : Final x) (t : Step x y) : False :=
  Demand.halt_of_ready (i := .eval) (x := x) (Demand.final_value h) ⟨y,t⟩

private theorem evalStep : Simulation WithST.dyn supply term weight (fun W => Rel W) .eval :=
  fun s ok t => simulate s ok t

private theorem transfer (h : Done x) (t : Rel Fresh.empty x.2 y.2) : Done y :=
  evalStep.forward step_unique stop
    (fun v r => Demand.value_final (r.value (Demand.final_value v))) valid_empty t h

end Region

open Region

/-- Arbitrarily changing the upper bound on reserved IDs leaves convergence unchanged,
independently of the public term's type. -/
theorem supply_independent (e : Closed source) (n m : Nat) :
    Converges n (compile e) ↔ Converges m (compile e) := by
  have t : Rel Fresh.empty (compile e) (compile e) := .refl (issued.compile e)
  exact ⟨fun h => transfer (x := (n,compile e)) h (y := (m,compile e)) t,
    fun h => transfer (x := (m,compile e)) h (y := (n,compile e)) t⟩

theorem local_equiv {A e f p} (he : Typed e A)
    (eq : compile e = Untyped.app (op .runST) p) (h : LocalResult p (compile f)) :
    Contextual A e f := by
  intro C hc
  have pair : Rel Fresh.empty (compile e) (compile f) := by
    rw [eq]
    have t := Rel.skip (W := Fresh.empty) (m := 0) h
    rw [lift_zero,lift_zero] at t; exact t
  have r := (Rel.refl (W := Fresh.empty) (issued.compile C)).subst
    (σ := fun _ => compile e) (τ := fun _ => compile f) (fun _ => pair)
  have ty := in_context he hc
  refine ⟨fun v => transfer v r, evalStep.backward step_unique stop ?_ valid_empty r⟩
  exact fun path _ _ _ => (soundnessAt .eval _ _ _ ty path).2

end Languages.SystemF.WithST
