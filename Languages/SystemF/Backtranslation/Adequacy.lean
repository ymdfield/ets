import Languages.SystemF.Backtranslation.Exec.Run
import Languages.SystemF.Observation.Preservation

/-! §8.4. If either side converges, no prefix exceeds its evaluation length. Correspondence at
that length yields a value of unit type. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ST.Erased Replay

theorem adequate : Adequate translation := by
  intro x y ok back
  have safe : Safe .eval (0,x) := by
    intro z s
    obtain ⟨typed,progress⟩ := soundnessAt .eval _ _ _ ok s
    refine ⟨fun no => ?_,fun t => isolation typed t⟩
    rcases progress with v | step
    · exact Bool.noConfusion (no.symm.trans (Demand.final_value v))
    · exact step
  let A : Replay.Locations Unit := fun _ _ _ => False
  have known : Known A 0 := fun h => False.elim h
  obtain ⟨P,t,u⟩ := Replay.Layout.of_back (A := A) back
  have both (k : Nat) (limit : ¬ (Far .eval k (0,x) ∧ Long k y)) :
      Converges 0 x ∧ Converges 0 y := by
    rcases Replay.evaluates k known safe t with ⟨l,f⟩ | ⟨m,v,_,s,b,h⟩
    · exact False.elim (limit ⟨l,f (u ())⟩)
    obtain rfl := unit_result (soundnessAt .eval _ _ _ ok s).1 b
    exact ⟨⟨_,s,Demand.value_final b⟩,
      ⟨_,h.unit (u ()),Demand.value_final (e := WithFix.erase WithFix.identity) rfl⟩⟩
  constructor
  · intro c
    obtain ⟨k,b⟩ := Far.bound c
    exact (both k fun l => b l.1).2
  · intro c
    obtain ⟨k,b⟩ := Far.bound c
    exact (both k fun l => b l.2).1

/-- Corollary 4. For each closed term of old type without strict updates, some closed `WithFix`
term agrees on convergence in every public context satisfying the same restriction. -/
theorem oldDefinability : OldDefinability :=
  definability_of_translation adequate

/-- Theorem 3. Public contexts without strict updates cannot distinguish closed terms contextually
equivalent in `WithFix`. -/
theorem contextualPreservation : ContextualPreservation :=
  preservation_of_definability oldDefinability

end Languages.SystemF.WithST.NoStrict
