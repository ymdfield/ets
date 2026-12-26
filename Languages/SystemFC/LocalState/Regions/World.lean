import Languages.SystemFC.Composition

/-! Along any `WithST` reduction sequence, ID issuance is monotone and retired IDs never become
active again. Ignore differences due to cell type substitution and sealing of local variables. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime

variable {g : WithPrelude source} {w v : World ops}

structure Advances (w v : World ops) : Prop where
  length : w.length ≤ v.length
  live : ∀ r, r < w.length → v[r]? = some .live → w[r]? = some .live

theorem Advances.refl (w) : Advances w w := ⟨Nat.le_refl _,fun _ _ => id⟩

theorem Advances.trans {u} (a : Advances w v) (b : Advances v u) : Advances w u :=
  ⟨Nat.le_trans a.length b.length, fun r lt h => a.live r lt (b.live r (Nat.lt_of_lt_of_le lt a.length) h)⟩

private theorem map_live (f : RegionDecl ops → RegionDecl ops)
    (h : ∀ x, f x = .live → x = .live) : Advances w (w.map f) := by
  refine ⟨by simp,fun r _ a => ?_⟩
  rw [List.getElem?_map] at a
  cases e : w[r]? with
  | none => rw [e] at a; cases a
  | some x => rw [e] at a; exact congrArg some (h x (Option.some.inj a))

theorem finish_advances (w : World ops) (r : Nat) (ks : Fin n → Kind) (ts : Fin k → Ty ops n) :
    Advances w (World.finish w r ks ts) ∧
    (World.finish w r ks ts)[r]? ≠ some .live := by
  unfold World.finish
  constructor
  · refine Advances.trans (v := w.set r (.retired ks (Fin.last n) (List.ofFn ts))) ?_
      (map_live _ (by rintro (_|_) e <;> first | rfl | cases e))
    refine ⟨by simp,fun j _ a => ?_⟩
    rw [List.getElem?_set] at a
    split at a
    · split at a <;> cases a
    · exact a
  · rw [List.getElem?_map,List.getElem?_set]
    simp only [↓reduceIte]
    split <;> intro h <;> cases h

private theorem after_eval (w : World ops) (Γ : Env ops n u m) (e : Tm ops n u m) :
    Advances w (World.afterEval w Γ e) := by
  unfold World.afterEval
  split
  · exact (finish_advances ..).1
  · split
    · apply map_live
      rintro (_|@⟨k,ks,d,xs⟩) h
      · rfl
      · cases k <;> simp only at h
        · cases h
        · split at h <;> cases h
    · exact .refl _
  · exact map_live _ (by rintro (_|_) e <;> first | rfl | cases e)
  · exact .refl _

private theorem after_root (w : World ops) (i : ST.Mode ops) (x : ST.Config ops i) :
    Advances w (World.afterRoot w i x) := by
  rcases i with (_|_|_) | ⟨_⟩ <;> first | exact .refl _ | exact after_eval ..

variable {i : (WithST g).dyn.Mode} {x y : (WithST g).dyn.Config i}

theorem world_step (h : (WithST g).dyn.Step i x y) : Advances x.1 y.1 := by
  induction h with
  | @root i x y a =>
    rcases a with ⟨e,_⟩ | b
    · exact e.symm ▸ after_root x.1 i x.2
    cases b with
    | enter =>
      exact ⟨by simp,fun _ lt h => (List.getElem?_append_left lt).symm.trans h⟩
    | newAtEqualState => exact .refl _
  | under _ _ ih => exact ih

theorem world_steps (h : (WithST g).dyn.Steps i x y) : Advances x.1 y.1 := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact (world_step s).trans ih

theorem no_reissue (h : (WithST g).dyn.Steps i x y) (issued : World.issued x.1 (.retired r)) :
    r < y.1.length ∧ ¬ World.issued y.1 (.live r) := by
  obtain ⟨_,_,_,_,e⟩ := issued
  have lt := (List.getElem?_eq_some_iff.mp e).choose
  have a := world_steps h
  exact ⟨Nat.lt_of_lt_of_le lt a.length,fun live => by cases e.symm.trans (a.live r lt live)⟩

end Languages.SystemFC.WithST
