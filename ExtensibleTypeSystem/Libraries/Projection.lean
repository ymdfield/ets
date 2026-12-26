import ExtensibleTypeSystem.Libraries.Mode

/-! Project an evaluation judgment with progress onto a deterministic judgment. Require a decrease
in a natural-number measure only when no step appears in the image. -/
namespace ETS.Dynamics

variable {D E : Dynamics} {i : D.Mode} {j : E.Mode}

structure Projection (D E : Dynamics) (i : D.Mode) (j : E.Mode)
    (ok : D.Config i → Prop) (view : D.Config i → E.Config j) (rank : D.Config i → Nat) : Prop where
  progress : ∀ ⦃x⦄, ok x → D.CanProgress i x
  preserve : ∀ ⦃x y⦄, ok x → D.Step i x y → ok y
  step : ∀ ⦃x y⦄, ok x → D.Step i x y →
    (view x = view y ∧ rank y < rank x) ∨ E.Step j (view x) (view y)
  final : ∀ ⦃x⦄, D.Final i x → E.Final j (view x)
  unique : ∀ ⦃x y z⦄, E.Step j x y → E.Step j x z → y = z
  stop : ∀ ⦃x y⦄, E.Final j x → E.Step j x y → False

namespace Projection
variable {ok : D.Config i → Prop} {view : D.Config i → E.Config j} {rank : D.Config i → Nat}
  (p : Projection D E i j ok view rank) {x y : D.Config i} {t : E.Config j}
include p

theorem steps (h : ok x) (s : D.Steps i x y) : E.Steps j (view x) (view y) := by
  induction s with
  | refl => exact .refl
  | cons a _ ih =>
    have b := ih (p.preserve h a)
    rcases p.step h a with ⟨e,_⟩ | c
    · rw [e]; exact b
    · exact .cons c b

private theorem advance (h : ok x) :
    ∃ y, D.Steps i x y ∧ ok y ∧ view x = view y ∧
      (D.Final i y ∨ ∃ z, D.Step i y z ∧ E.Step j (view y) (view z)) := by
  generalize eq : rank x = k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    rcases p.progress h with f | ⟨z,s⟩
    · exact ⟨x,.refl,h,rfl,.inl f⟩
    rcases p.step h s with ⟨e,lt⟩ | a
    · obtain ⟨y,b,c,d,f⟩ := ih _ (eq ▸ lt : rank z < k) (p.preserve h s) rfl
      exact ⟨y,.cons s b,c,e.trans d,f⟩
    · exact ⟨x,.refl,h,rfl,.inr ⟨z,s,a⟩⟩

theorem lift_step (h : ok x) (s : E.Step j (view x) t) :
    ∃ y, D.Steps i x y ∧ ok y ∧ view y = t := by
  obtain ⟨y,b,c,d,f | ⟨z,a,k⟩⟩ := p.advance h
  · rw [d] at s
    exact (p.stop (p.final f) s).elim
  · rw [d] at s
    exact ⟨z,b.trans (.cons a .refl),p.preserve c a,p.unique k s⟩

theorem lift_steps (h : ok x) (s : E.Steps j (view x) t) :
    ∃ y, D.Steps i x y ∧ ok y ∧ view y = t := by
  generalize eq : view x = u at s
  induction s generalizing x with
  | refl => exact ⟨x,.refl,h,eq⟩
  | cons a _ ih =>
    rw [← eq] at a
    obtain ⟨y,b,c,d⟩ := p.lift_step h a
    obtain ⟨z,k,m,e⟩ := ih c d
    exact ⟨z,b.trans k,m,e⟩

theorem converges_iff (h : ok x) : D.Converges i x ↔ E.Converges j (view x) := by
  constructor
  · rintro ⟨y,s,f⟩
    exact ⟨_,p.steps h s,p.final f⟩
  · rintro ⟨t,s,f⟩
    obtain ⟨y,b,c,rfl⟩ := p.lift_steps h s
    obtain ⟨z,k,_,e,g | ⟨_,_,a⟩⟩ := p.advance c
    · exact ⟨z,b.trans k,g⟩
    · rw [e] at f
      exact (p.stop f a).elim

end Projection
end ETS.Dynamics
