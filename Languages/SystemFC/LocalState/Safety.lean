import Languages.SystemFC.LocalState.Progress.Exec

/-! Theorem 1. Finite executions from arbitrary typed initial configurations. State progress of
execution judgments at entry to `run`. Inspect heaps and addresses at arbitrary execution
positions, even inside casts and `bind`. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime

theorem soundness : soundnessGoal :=
  fun g wf good => (soundness_iff (WithST g) _).mpr ⟨progress wf good,preservationAtStart wf⟩

variable {g : WithPrelude source} {w : World ops} {n r : Nat} {Γ : Env ops n 0 0}

private def FreshAt (w : World ops) : ST.Mode ops → Prop
  | .inl .top => True
  | .inl (.eval _ _ _ Γ) | .inl (.val _ _ _ Γ) | .inr (.exec _ _ _ Γ _) => unused Γ w.length

private theorem freshAt {i j} (E : Ctx (Frames g) i j) (x : ST.Config ops i)
    (p : Present w j (enclose E (w,x)).2) (u : FreshAt w j) : FreshAt w i := by
  induction E with
  | hole => exact u
  | wrap f _ ih =>
    apply ih (present_frame f p).1
    rcases f with ⟨f|e⟩ | f | e
    · cases f <;> try exact u
      · intro _ _ h; cases h
      · exact unusedTy.mpr u
    · cases e
    · cases f <;> try exact u
      all_goals
        refine unusedStore.mpr ⟨?_,u⟩
        have live := p.1
        rintro rfl
        simp at live
    · cases e

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

private theorem runSafe {z : ST.State ops n 0 0} {A}
    (E : Ctx (Frames g) (eval n 0 0 Γ) (.inl .top))
    (ok : OK (WithST g) (WithST g).start (enclose E (w,closeRun r z)) A) :
    (WithST g).dyn.CanProgress (exec n 0 0 Γ r) (w,z) := by
  obtain ⟨_,_,_,ty⟩ := typed_context E (w,closeRun r z) ok
  obtain ⟨heap,t⟩ := execInv (runInv ty).1
  have p : Present (enclose E (w,closeRun r z)).1 (.inl .top) (enclose E (w,closeRun r z)).2 :=
    (present_stack (ok_iff.mp ok).1).1
  obtain ⟨live,u⟩ := (present_run r z).mp (present_context E (w,closeRun r z) p)
  rw [context_world] at p
  have fresh : unused Γ w.length := freshAt E (closeRun r z) p trivial
  have ne : w.length ≠ r := by rintro rfl; simp at live
  have q := Base.coRefl (storeKind (h := z.1) heap.2.1)
  rcases execProgress wf good (smaller wf good w _) (Nat.le_refl _)
      (unusedStore.mpr ⟨ne,fresh⟩) u heap t q (fun _ => plain_scope.mpr live) with ⟨x,h⟩|m
  · rcases z with ⟨H,e⟩
    change e = _ at h
    subst e
    left
    apply IC.derives_facts.mpr
    exact Derives.apply (R := finals)
      (.inr (.inl ⟨.execDone _ _ _ r Γ H _ x,⟨rfl⟩⟩)) (fun i => nomatch i)
  · exact .inr m

/-- Each conclusion may use any evaluation context decomposing the reached configuration. The ban
on retired IDs extends to every subsequent finite execution from there. -/
theorem theorem1 {x y : World ops × Tm ops 0 0 0} {T} (ok : OK (WithST g) (WithST g).start x T)
    (steps : (WithST g).dyn.Steps (WithST g).start x y) :
    OK (WithST g) (WithST g).start y T ∧ (WithST g).dyn.CanProgress (WithST g).start y ∧
    (∀ {i} (E : Ctx (Frames g) i (.inl .top)) (a : World ops × ST.Config ops i),
      y = enclose E a → AtFocus g i a.2) ∧
    (∀ {n r w} {Γ : Env ops n 0 0} (E : Ctx (Frames g) (eval n 0 0 Γ) (.inl .top))
      (z : ST.State ops n 0 0), y = enclose E (w,closeRun r z) →
      (WithST g).dyn.CanProgress (exec n 0 0 Γ r) (w,z)) ∧
    (∀ {n u m r w ρ i B x e} {Γ : Env ops n u m} {h : Heap ops n u m}
      (E : Ctx (Frames g) (exec n u m Γ r) (.inl .top)), y = enclose E (w,h,e) →
      Access x e → Matches (loc ρ i B) x → ρ = .live r ∧ ∃ lt : i < h.1, B = h.2.1 ⟨i,lt⟩) ∧
    (∀ {n u m w s A x z ρ τ i j B C} {Γ : Env ops n u m}
      (E : Ctx (Frames g) (eval n u m Γ) (.inl .top)), y = enclose E (w,eqSTRef s A x z) →
      Matches (loc ρ i B) x → Matches (loc τ j C) z →
      ρ = τ ∧ SameStore Γ w i j B C ρ ∧ (decide (ρ = τ ∧ i = j) = true ↔ i = j)) ∧
    (∀ {n u m r t w} {Γ : Env ops n u m} {z : ST.State ops n u m}
      (E : Ctx (Frames g) (exec n u m Γ r) (.inl .top)), World.issued y.1 (.retired t) →
      (WithST g).dyn.Steps (WithST g).start y (enclose E (w,z)) → r ≠ t) := by
  have safe := soundness g wf good
  obtain ⟨h,p⟩ := safe x y T ok steps
  refine ⟨h,p,fun E a eq => typed_context E a (eq ▸ h),?_,?_,?_,?_⟩
  · intro n r w Γ E z eq
    exact runSafe wf good E (r := r) (z := z) (eq ▸ h)
  · intro n u m r w ρ i B x e Γ H E eq
    exact access_before_step wf good E (eq ▸ h)
  · intro n u m w s A x z ρ τ i j B C Γ E eq
    exact comparison_isolated wf good E (eq ▸ h)
  · intro n u m r t w Γ z E retired more
    exact no_retired_exec E more retired (safe y _ T h more).1

end Languages.SystemFC.WithST
