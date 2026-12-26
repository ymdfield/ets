import Languages.SystemFC.LocalState.Observation.Convergence

/-! Theorem 2, paper proof §3.1. Even after replacing a suspended heap, only the store type
determines the local judgment's context. Leave the administrative step count unspecified when
reconstructing an erased segment. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {w : World ops} {n r : Nat} {Γ : Env ops n 0 0}

private def Replaceable (g : WithPrelude source) (w : World ops) :
    ∀ i, ST.Config ops i → Prop
  | .inr (.exec n u m Γ r), (h,e) =>
      ∀ ys : Fin h.1 → Tm ops n u m, (∀ i, plain w n (ys i)) →
        Stacked g w (exec n u m Γ r) (⟨h.1,h.2.1,ys⟩,e)
  | _,_ => True

private theorem replaceStack {i} {a : ST.Config ops i} (s : Stacked g w i a) :
    Replaceable g w i a := by
  induction s with
  | @focus i x p f =>
    rcases i with a|⟨_⟩
    · cases a <;> trivial
    intro ys v
    exact .focus ⟨p.1,(fun j => ⟨(p.2.1 j).1,v j⟩),p.2.2⟩ f
  | underRun | underTabs => trivial
  | @wrap i j x f keep stack ih =>
    rcases j with a|⟨n,u,m,Γ,r⟩
    · cases a <;> trivial
    rcases f with ⟨f⟩|f|e
    · cases f
    · cases f
      case underBind s A B k state =>
        intro ys v
        exact Stack.wrap (plugFrame := act g) (.inr (.inl (.underBind _ _ _ r Γ s A B k state)))
          keep (ih ys v)
      case underCast q =>
        intro ys v
        exact Stack.wrap (plugFrame := act g) (.inr (.inl (.underCast _ _ _ r Γ q))) keep (ih ys v)
      case' ordinary h =>
        intro ys v
        refine Stack.wrap (plugFrame := act g)
          (.inr (.inl (.ordinary _ _ _ r Γ ⟨h.1,h.2.1,ys⟩))) ?_ stack
      case' forceGet s A h state =>
        intro ys v
        refine Stack.wrap (plugFrame := act g)
          (.inr (.inl (.forceGet Γ r ⟨h.1,h.2.1,ys⟩ s A state))) ?_ stack
      case' forceSet s A h y state =>
        intro ys v
        refine Stack.wrap (plugFrame := act g)
          (.inr (.inl (.forceSet Γ r ⟨h.1,h.2.1,ys⟩ s A y state))) ?_ stack
      all_goals
        intro t p
        have a := keep t p
        exact ⟨a.1,(fun j => ⟨(a.2.1 j).1,v j⟩),a.2.2⟩
    · cases e

variable (wf : PreservationReq g)
include wf

private theorem preserveContext {i j} (E : Ctx (Frames g) i j)
    {a b : ST.Config ops i} (p : Active i a ∧ Pres g w w i a b) :
    Active j (enclose E (w,a)).2 ∧ Pres g w w j (enclose E (w,a)).2 (enclose E (w,b)).2 := by
  induction E with
  | hole => exact p
  | wrap f _ ih => exact presFrame wf f ih

/-- Any heap with the same sequence of cell types may replace the original. Replacement is not a
reduction step. -/
theorem replace_heap {T} {h : Heap ops n 0 0} {e : Tm ops n 0 0}
    (E : Ctx (Frames g) (exec n 0 0 Γ r) (.inl .top))
    (ok : OK (WithST g) (WithST g).start (enclose E (w,h,e)) T)
    (ys : Fin h.1 → Tm ops n 0 0)
    (cells : ∀ i, Holds g (.has (extendStore Γ r h.2.1) (ys i) (h.2.1 i)) ∧ plain w n (ys i)) :
    OK (WithST g) (WithST g).start (enclose E (w,⟨h.1,h.2.1,ys⟩,e)) T := by
  have p : ExecPres g Γ r w w (h,e) (⟨h.1,h.2.1,ys⟩,e) := by
    intro A heap t s
    exact ⟨.same,replaceStack s ys (fun i => (cells i).2),
      ⟨heap.1,heap.2.1,fun i => (cells i).1⟩,sameStores,t⟩
  have a := (preserveContext wf E (w := w) (a := (h,e)) (b := (⟨h.1,h.2.1,ys⟩,e))
    ⟨trivial,p⟩).2 (T := T)
  obtain ⟨s,t⟩ := ok_iff.mp ok
  apply ok_iff.mpr
  change Stacked g (enclose E (w,h,e)).1 (.inl .top) _ at s
  rw [context_world] at s
  obtain ⟨b,k⟩ := a t s
  refine ⟨?_,k⟩
  change Stacked g (enclose E (w,⟨h.1,h.2.1,ys⟩,e)).1 (.inl .top) _
  rw [context_world]
  exact b

open Languages.SystemFC.WithST.Erased
local notation "inside" => ETS.plug (Frame := Erased.Frame) (C := Erased.Config) Erased.fill
variable (good : ProgressReq g)
include good

/-- Replay the same local segment in two erased evaluation contexts and reconstruct each typed
execution. -/
theorem typed_replay {A B} {u v : Machine} {x z : Erased.State}
    (E F : Ctx Erased.Frame .eval .eval)
    (hu : OK (WithST g) (WithST g).start u A) (hv : OK (WithST g) (WithST g).start v B)
    (left : view u = inside E x) (right : view v = inside F x)
    {D : Type} {record : ∀ i, Erased.Config i → Erased.Config i → D → D} {a b k}
    (no : ∀ l, l < k → ∀ y c, dyn.Segment record .eval l x a y c → ¬ Ready .eval y)
    (s : dyn.Segment record .eval k (view u) a z b) :
    ∃ y, dyn.Segment record .eval k x a y b ∧ z = inside E y ∧
      dyn.Segment record .eval k (view v) a (inside F y) b ∧
      (∃ u', (WithST g).dyn.Steps (WithST g).start u u' ∧
        OK (WithST g) (WithST g).start u' A ∧ view u' = z) ∧
      (∃ v', (WithST g).dyn.Steps (WithST g).start v v' ∧
        OK (WithST g) (WithST g).start v' B ∧ view v' = inside F y) := by
  have first := restore_prefix wf good hu s.steps
  rw [left] at s
  obtain ⟨y,t,e,p⟩ := Erased.replay E F no s
  rw [← right] at p
  exact ⟨y,t,e,p,first,restore_prefix wf good hv p.steps⟩

end Languages.SystemFC.WithST
