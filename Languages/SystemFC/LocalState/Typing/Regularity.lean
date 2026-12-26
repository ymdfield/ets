import Languages.SystemFC.LocalState.Typing.Formation
import Languages.SystemFC.LocalState.Typing.Primitives
import Languages.SystemFC.Safety.Typing.Regularity

/-! Regularity for preservation in Theorem 1. Form public constant types in the empty context and
weaken them at use sites. Derive kinds of internal projections from the original ST type
arguments. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Role Kind
open Base (kindVar kindConst kindApp kindAll validTy)
variable {g : WithPrelude source} {n u m : Nat} {Γ : Env ops n u m}
  {s A B : Ty ops n} {k : Kind}

theorem kindRef (hs : Holds g (.kind Γ s star)) (ha : Holds g (.kind Γ A star)) :
    Holds g (.kind Γ (stref s A) star) :=
  kindApp (kindApp (kindConst (h := refHead) (rs := [N,R]) (validOfKind hs) rfl) hs) ha

theorem kindFn (a : Holds g (.kind Γ A star)) (b : Holds g (.kind Γ B star)) :
    Holds g (.kind Γ (fn A B) star) :=
  kindApp (kindApp (kindConst (h := arrow) (rs := [R,R]) (validOfKind a) rfl) a) b

theorem kindUnit (ok : Holds g (.valid Γ)) : Holds g (.kind Γ unitTy star) := by
  apply kindConst (rs := []) ok
  change (g.val.adt unitName).map _ = _
  rw [g.property.1]; rfl

private theorem kindBool (ok : Holds g (.valid Γ)) : Holds g (.kind Γ boolTy star) := by
  apply kindConst (rs := []) ok
  change (g.val.adt boolName).map _ = _
  rw [g.property.2.1]; rfl

theorem schemeKind (g : WithPrelude source) (p : Prim) :
    Holds g (.kind .empty (scheme p) star) := by
  have a := validTy (Base.validEmpty (δ := rules g)) star
  have b := validTy a star
  have c := validTy b star
  have x := kindVar b 0
  have y := kindVar b 1
  cases p
  case pure => exact kindAll (kindAll (kindFn y (kindST x y)))
  case runST => exact kindAll (kindFn (kindAll (kindST y x)) (kindVar a 0))
  case bind =>
    have z := kindVar c 0
    have t := kindVar c 1
    have u := kindVar c 2
    exact kindAll (kindAll (kindAll (kindFn (kindST z t) (kindFn (kindFn t (kindST z u)) (kindST z u)))))
  case newSTRef => exact kindAll (kindAll (kindFn x (kindST y (kindRef y x))))
  case readSTRef => exact kindAll (kindAll (kindFn (kindRef x y) (kindST x y)))
  case writeSTRef => exact kindAll (kindAll (kindFn (kindRef x y) (kindFn y (kindST x (kindUnit b)))))
  case modifySTRef | modifySTRef' =>
    exact kindAll (kindAll (kindFn (kindRef x y) (kindFn (kindFn y y) (kindST x (kindUnit b)))))
  case eqSTRef => exact kindAll (kindAll (kindFn (kindRef x y) (kindFn (kindRef x y) (kindBool b))))

theorem kindSTInv (h : Holds g (.kind Γ (st s A) k)) :
    Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) :=
  Base.kindBinInv (k := star) (l := star) (rs := [N,R]) rfl h

theorem coRegular (wf : PreservationReq g) {γ r} (h : Holds g (.coEq Γ γ r A B)) :
    ∃ k, Holds g (.kind Γ A k) ∧ Holds g (.kind Γ B k) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.RegularCo (rules g)) from cases.derive h
  refine staticCases (Base.RegularCoCases (wellFormed.mp wf)) ?_
  rintro j ⟨a,b⟩ _ ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    obtain ⟨_,l,r⟩ := ih (0 : Fin 1)
    obtain ⟨s,x⟩ := kindSTInv l
    obtain ⟨t,y⟩ := kindSTInv r
  case stateEq => exact ⟨_,s,t⟩
  case resultEq => exact ⟨_,x,y⟩

theorem termRegular (wf : PreservationReq g) {e} (h : Holds g (.has Γ e A)) :
    Holds g (.kind Γ A star) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.RegularTerm (rules g)) from cases.derive h
  refine staticCases (Base.RegularTermCases (wellFormed.mp wf) (coRegular wf)) ?_
  rintro j ⟨a,b⟩ ps ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  case primTy =>
    exact Base.KindRules.rename (schemeKind g _) (ps (0 : Fin 1)) (Base.supportsEmpty _)
      Fin.elim0 (fun i => nomatch i)
  case locTy =>
    rename_i mem
    have a := ps (0 : Fin 1)
    exact kindRef (liveKind (validOfKind a) (fun f => f _ _ mem)) a
  case retiredLocTy =>
    have a := ps (0 : Fin 1)
    exact kindRef (.apply (.inr (.inl ⟨.retiredTy _ _ _ _ _,⟨rfl⟩⟩))
      (Fin.cases (validOfKind a) (fun i => nomatch i))) a
  case runTy => exact ps (1 : Fin 2)
  case getTy =>
    obtain ⟨s,a⟩ := Base.kindBinInv (k := star) (l := star) (rs := [N,R]) rfl (ih (0 : Fin 1))
    exact kindST s a
  case setTy =>
    have a := ih (0 : Fin 2)
    exact kindST (Base.kindBinInv (k := star) (l := star) (rs := [N,R]) rfl a).1 a
  case seqTy => exact ih (1 : Fin 2)

end Languages.SystemFC.WithST
