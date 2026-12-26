import Languages.SystemFC.LocalState.Regions.World

/-! Targets of heap operations and heaps suspended during ordinary evaluation. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {n u m r : Nat} {Γ : Env ops n u m} {h : Heap ops n u m}
  {s A : Ty ops n} {x e : Tm ops n u m}

inductive Access (x : Tm ops n u m) : Tm ops n u m → Prop where
  | read {s A : Ty ops n} : Access x (getST s A x)
  | write {s A : Ty ops n} {y} : Access x (setST s A x y)

theorem suspended_heap {g : WithPrelude source} {Δ : Env ops n u m}
    (f : (WithST g).dyn.Frame (eval n u m Δ) (exec n u m Γ r)) :
    ∃ h, ∀ w x, ((WithST g).dyn.fill f (w,x)).2.1 = h := by
  rcases f with f | f | f
  · cases f
  · cases f <;> exact ⟨_,fun _ _ => rfl⟩
  · cases f

/-- Given a path in typed evaluation, replay the same segment in any two outer contexts. Do not
assume every whole step follows the specified path. -/
theorem replay_under {g : WithPrelude source} {i j : (WithST g).dyn.Mode}
    (E : Ctx (WithST g).dyn.Frame (eval n u m Γ) i)
    (F : Ctx (WithST g).dyn.Frame (eval n u m Γ) j)
    {B : Type} {record : ∀ i, (WithST g).dyn.Config i → (WithST g).dyn.Config i → B → B}
    {l a b y z}
    (s : (WithST g).dyn.Segment record (eval n u m Γ) l y a z b) :
    (WithST g).dyn.Segment record i l
      (ETS.plug (C := (WithST g).dyn.Config) (WithST g).dyn.fill E y) a
      (ETS.plug (C := (WithST g).dyn.Config) (WithST g).dyn.fill E z) b ∧
    (WithST g).dyn.Segment record j l
      (ETS.plug (C := (WithST g).dyn.Config) (WithST g).dyn.fill F y) a
      (ETS.plug (C := (WithST g).dyn.Config) (WithST g).dyn.fill F z) b :=
  ⟨s.context E,s.context F⟩

end Languages.SystemFC.WithST
