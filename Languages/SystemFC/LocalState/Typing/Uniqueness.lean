import Languages.SystemFC.LocalState.Typing.Regularity
import Languages.SystemFC.Safety.Preservation.Casts

/-! Match cast reduction premises against typing. The result type of execution is determined by
that of the action typed under the same store declaration. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n u m : Nat} {Γ : Env ops n u m}
  {A B C D : Ty ops n} {γ : Co ops n u} {r s : Role}

theorem coUnique (h : Holds g (.coEq Γ γ r A B)) (h' : Holds g (.coEq Γ γ s C D)) :
    r = s ∧ A = C ∧ B = D := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.UniqueCo (rules g)) from
    cases.derive h _ _ _ _ rfl h'
  refine staticCases Base.uniqueCoCases ?_
  rintro i ⟨a,b⟩ _ ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    intro δ t X Y same other
    obtain ⟨⟨p,q⟩,ps⟩ := extension other (by rw [← same]; exact True.intro)
    cases p <;> rcases q with ⟨e⟩ <;> cases e <;> try cases (Tree.node.inj same).1
    have c := Base.unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    obtain ⟨_,l,r⟩ := ih (0 : Fin 1) _ _ _ _ c (ps (0 : Fin 1))
    obtain ⟨_,rfl,rfl⟩ := Base.binInj l
    obtain ⟨_,rfl,rfl⟩ := Base.binInj r
    exact ⟨rfl,rfl,rfl⟩

theorem termUnique {e} (h : Holds g (.has Γ e A)) (h' : Holds g (.has Γ e B)) : A = B := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.UniqueTerm (rules g)) from cases.derive h B h'
  refine staticCases (Base.uniqueTermCases coUnique) ?_
  rintro i ⟨a,b⟩ _ ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro B t
  case primTy => exact (primInv t).1.symm
  case locTy | retiredLocTy => exact (locInv t).1.symm
  case getTy => exact (getInv t).1.symm
  case setTy => exact (setInv t).1.symm
  case seqTy => exact ih (1 : Fin 2) _ (seqInv t).2
  case runTy =>
    rename_i n u m Γ r size e A ts xs _
    exact ih (0 : Fin 2) _ (runInv (z := (⟨size,ts,xs⟩,e)) t).1
  case execTy =>
    rename_i size n u m Γ r ts xs e A _ _
    have action := (execInv (z := (⟨size,ts,xs⟩,e)) t).2
    exact (Base.binInj (ih (.inl (0 : Fin 1)) _ action)).2.2

instance : Base.StaticFacts (rules g) (globals g) where
  unique := termUnique
  coUnique := coUnique
  regular := fun wf => termRegular (wellFormed.mpr wf)
  coRegular := fun wf => coRegular (wellFormed.mpr wf)
  cases := by
    intro P core ext
    refine staticCases core ?_
    rintro j ⟨a,b⟩ _ _
    apply ext
    cases a <;> rcases b with ⟨rfl⟩ <;> exact True.intro

end Languages.SystemFC.WithST
