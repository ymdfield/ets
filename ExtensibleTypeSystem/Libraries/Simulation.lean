import ExtensibleTypeSystem.Libraries.Fresh
import ExtensibleTypeSystem.Libraries.Mode

/-! Simulation of deterministic evaluation preserving a correspondence between identifiers.
Advance local computations confined to the left in finite sequences, requiring the left term
to shrink across each sequence. -/
namespace ETS.Fresh
variable {T : Type} (D : Dynamics) (supply : ∀ i, D.Config i → Nat)
  (term : ∀ i, D.Config i → T) (weight : T → Nat) (R : Names → T → T → Prop)

def MatchStep (W : Names) (i j : D.Mode) (x z : D.Config i) (y : D.Config j) :=
  (∃ V, ∃ d, Extends W V ∧ D.Step j y d ∧ Valid V (supply i z) (supply j d) ∧
    R V (term i z) (term j d)) ∨
  (∃ u, D.Steps i z u ∧ weight (term i u) < weight (term i x) ∧
    Valid W (supply i u) (supply j y) ∧ R W (term i u) (term j y))

def Simulation (i : D.Mode) :=
  ∀ {x z y W}, D.Step i x z → Valid W (supply i x) (supply i y) →
    R W (term i x) (term i y) → MatchStep D supply term weight R W i i x z y

variable {D supply term weight R} {W : Names} {i j : D.Mode} {x z : D.Config i}

theorem MatchStep.under {k l} {y : D.Config j}
    (h : MatchStep D supply term weight R W i j x z y) (f : D.Frame i k) (g : D.Frame j l)
    (left : ∀ a, supply k (D.fill f a) = supply i a)
    (right : ∀ b, supply l (D.fill g b) = supply j b)
    (smaller : ∀ a, weight (term i a) < weight (term i x) →
      weight (term k (D.fill f a)) < weight (term k (D.fill f x)))
    (keep : ∀ {V}, Extends W V → ∀ a b, R V (term i a) (term j b) →
      R V (term k (D.fill f a)) (term l (D.fill g b))) :
    MatchStep D supply term weight R W k l (D.fill f x) (D.fill f z) (D.fill g y) := by
  rcases h with ⟨V,d,ext,s,ok,t⟩ | ⟨u,s,lt,ok,t⟩
  · refine .inl ⟨V,_,ext,.under g s,?_,keep ext _ _ t⟩
    rw [left,right]; exact ok
  · refine .inr ⟨_,s.under f,smaller u lt,?_,keep (fun _ _ r => r) _ _ t⟩
    rw [left,right]; exact ok

variable (simulate : Simulation D supply term weight R i)
  (unique : ∀ {a b c}, D.Step i a b → D.Step i a c → b = c)
  (stop : ∀ {a b}, D.Final i a → D.Step i a b → False)
  {y : D.Config i}
include unique stop simulate

theorem Simulation.forward (final : ∀ {x y W}, D.Final i x → R W (term i x) (term i y) → D.Final i y)
    (ok : Valid W (supply i x) (supply i y)) (t : R W (term i x) (term i y))
    (h : D.Converges i x) : D.Converges i y := by
  revert W y
  refine Dynamics.Converges.induct (P := fun x => ∀ {W y}, Valid W (supply i x) (supply i y) →
    R W (term i x) (term i y) → D.Converges i y) unique stop ?_ h
  intro x c ih W y valid r
  rcases c.progress with f | ⟨z,s⟩
  · exact ⟨_,.refl,final f r⟩
  rcases simulate s valid r with ⟨_,d,_,a,v,u⟩ | ⟨_,b,_,v,u⟩
  · obtain ⟨_,l,f⟩ := ih s .refl (y := d) v u
    exact ⟨_,.cons a l,f⟩
  · exact ih s b (y := y) v u

/-- In the reverse direction, use progress of reachable left configurations only when the right
converges. If the remaining step count on the right does not decrease, the left term shrinks. -/
theorem Simulation.backward
    (progress : ∀ {u v W}, D.Steps i x u → D.Converges i v →
      Valid W (supply i u) (supply i v) → R W (term i u) (term i v) → D.CanProgress i u)
    (ok : Valid W (supply i x) (supply i y)) (t : R W (term i x) (term i y))
    (h : D.Converges i y) : D.Converges i x := by
  let back := fun v => ∀ {u W}, D.Steps i x u → Valid W (supply i u) (supply i v) →
    R W (term i u) (term i v) → D.Converges i u
  refine Dynamics.Converges.induct (P := back) unique stop ?_ h .refl ok t
  intro v c next u W path valid r
  induction u using WellFounded.induction (measure (fun a => weight (term i a))).wf generalizing W with
  | h u ih =>
    rcases progress path c valid r with f | ⟨z,s⟩
    · exact ⟨_,.refl,f⟩
    rcases simulate s valid r with ⟨_,_,_,a,p,q⟩ | ⟨w,l,lt,p,q⟩
    · obtain ⟨_,steps,f⟩ := next a .refl (path.trans (.cons s .refl)) p q
      exact ⟨_,.cons s steps,f⟩
    · have steps := Dynamics.Steps.cons s l
      obtain ⟨_,rest,f⟩ := ih w lt (path.trans steps) p q
      exact ⟨_,steps.trans rest,f⟩

end ETS.Fresh
