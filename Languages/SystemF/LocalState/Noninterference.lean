import ExtensibleTypeSystem.Libraries.Noninterference
import Languages.SystemF.Observation.Context

/-! §5.1. The caller's heap is an argument of the evaluation frame, not of ordinary evaluation.
Replay the same segment, including root observations, until control returns to the outside. -/
namespace Languages.SystemF.WithST
open ETS ST.Erased

variable {A : Type} {record : ∀ i, Config i → Config i → A → A} {a b : A}
  {j : Mode} {x : State} {z : Config j}
local notation "inside" => plug (C := WithST.dyn.Config) (Frame := WithST.dyn.Frame) WithST.dyn.fill

/-- Provided no prefix shorter than `n` ends in a value, the outer finite sequence coincides
exactly with a finite ordinary evaluation sequence. The last step may reach a value. -/
theorem noninterference {n : Nat} (E : Ctx WithST.dyn.Frame .eval j)
    (pending : ∀ l, l < n → ∀ y c, WithST.dyn.Segment record .eval l x a y c →
      Demand.value y.2 = false) :
    WithST.dyn.Segment record j n (inside E x) a z b ↔
      ∃ y, WithST.dyn.Segment record .eval n x a y b ∧ z = inside E y :=
  Dynamics.Segment.context_iff (D := WithST.dyn) (fun i x => Demand.ready i x = false)
    (fun {_ _} f {_} => Demand.wrap_pending f) (fun f p t => Demand.invert f t p) E pending

/-- Replay the same ordinary evaluation in any context with different suspended heaps. -/
theorem replay {n : Nat} {k : Mode} (E : Ctx WithST.dyn.Frame .eval j)
    (F : Ctx WithST.dyn.Frame .eval k)
    (pending : ∀ l, l < n → ∀ y c, WithST.dyn.Segment record .eval l x a y c →
      Demand.value y.2 = false)
    (s : WithST.dyn.Segment record j n (inside E x) a z b) :
    ∃ y, WithST.dyn.Segment record .eval n x a y b ∧ z = inside E y ∧
      WithST.dyn.Segment record k n (inside F x) a (inside F y) b := by
  obtain ⟨y,t,eq⟩ := (noninterference E pending).mp s
  exact ⟨y,t,eq,t.context F⟩

theorem suspended_heap {r} (f : ST.Erased.Frame .eval (.exec r)) :
    ∃ h, ∀ x, (ST.Erased.fill f x).2.1 = h := by
  cases f <;> exact ⟨_,fun _ => rfl⟩

end Languages.SystemF.WithST
