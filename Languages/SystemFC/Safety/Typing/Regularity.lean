import Languages.SystemFC.Safety.Typing.Kinding

/-! Lemmas 24–26. Both sides of an equality have the same kind. In particular, Co_Nth compares
argument kinds at the same position of the same type constant. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Judgment Kind Role

section
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} [CoreRules D g] {n u m p : Nat} {Γ : Env E n u m}
  {A B : Ty E n} {k l : Kind} {r : Role}

include g

theorem kindBinInv {h rs result} (d : info g h = some (.arr k (.arr l star),rs))
    (e : Derives D (.kind Γ (bin h A B) result)) :
    Derives D (.kind Γ A k) ∧ Derives D (.kind Γ B l) := by
  obtain ⟨_,f,b⟩ := kindAppInv e
  obtain ⟨_,c,a⟩ := kindAppInv f
  obtain ⟨_,decl⟩ := kindConstInv c
  cases d.symm.trans decl
  exact ⟨a,b⟩

theorem kindPropInv (h : Derives D (.kind Γ (propTy k r A B) star)) :
    Derives D (.kind Γ A k) ∧ Derives D (.kind Γ B k) :=
  kindBinInv (k := k) (l := k) (rs := [r,r]) rfl h

variable [KindRules D]

theorem kindAppsUnique {h : TyConst E} {xs ys : Fin p → Ty E n}
    (a : Derives D (.kind Γ (tyApps h xs) k)) (b : Derives D (.kind Γ (tyApps h ys) l)) :
    k = l ∧ ∀ i, ∃ j, Derives D (.kind Γ (xs i) j) ∧ Derives D (.kind Γ (ys i) j) := by
  induction p generalizing k l with
  | zero => exact ⟨KindRules.unique (A := constant h) a b,fun i => nomatch i⟩
  | succ p ih =>
    rw [appsSucc] at a b
    obtain ⟨_,f,x⟩ := kindAppInv a
    obtain ⟨_,h,y⟩ := kindAppInv b
    obtain ⟨e,init⟩ := ih f h
    cases e
    exact ⟨rfl,Fin.lastCases ⟨_,x,y⟩ init⟩

private theorem kindLookup (ok : Derives D (.valid Γ)) :
    (∀ i, Derives D (.kind Γ (Γ.cos i).ty star)) ∧
    (∀ i, Derives D (.kind Γ (Γ.terms i) star)) := by
  induction Γ with
  | empty => exact ⟨(fun i => nomatch i),fun i => nomatch i⟩
  | localDecl Γ d ih =>
    obtain ⟨cs,ts⟩ := ih (KindRules.drop ok)
    have wk {A} (x : Derives D (.kind Γ A star)) : Derives D (.kind (.localDecl Γ d) A star) := by
      simpa only [renameId] using KindRules.rename x ok (fun _ _ _ _ l => l _ _) id (fun _ => rfl)
    exact ⟨fun i => wk (cs i),fun i => wk (ts i)⟩
  | ty Γ k ih =>
    obtain ⟨cs,ts⟩ := ih (validTyInv ok)
    constructor
    · intro i
      have a := KindRules.rename (cs i) ok (fun _ t _ _ _ => (t ..).mpr) Fin.castSucc (fun j => snoc_castSucc Γ.types k j)
      simp only [Env.cos,Eqn.ty,Eqn.map,propTy,bin,renameAsSubst,substApp,substConstant] at a ⊢
      exact a
    · intro i
      exact KindRules.rename (ts i) ok (fun _ t _ _ _ => (t ..).mpr) Fin.castSucc (fun j => snoc_castSucc Γ.types k j)
  | co Γ q ih =>
    have a := validCoInv ok
    obtain ⟨cs,ts⟩ := ih (KindRules.valid a)
    have wk {A} (x : Derives D (.kind Γ A star)) : Derives D (.kind (.co Γ q) A star) := by
      simpa only [renameId] using KindRules.rename x ok (fun _ _ c _ _ => (c ..).mpr) id (fun _ => rfl)
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => rw [Env.cos,snoc_last]; exact wk a
      | cast j => rw [Env.cos,snoc_castSucc]; exact wk (cs j)
    · exact fun i => wk (ts i)
  | tm Γ T ih =>
    have a := validTmInv ok
    obtain ⟨cs,ts⟩ := ih (KindRules.valid a)
    have wk {A} (x : Derives D (.kind Γ A star)) : Derives D (.kind (.tm Γ T) A star) := by
      simpa only [renameId] using KindRules.rename x ok (fun _ _ _ x _ => (x ..).mpr) id (fun _ => rfl)
    refine ⟨fun i => wk (cs i),?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => rw [Env.terms,snoc_last]; exact wk a
    | cast j => rw [Env.terms,snoc_castSucc]; exact wk (ts j)

def RegularCo (D : IC (Judgment E)) : Judgment E → Prop
    | .coEq Γ _ _ A B => ∃ k, Derives D (.kind Γ A k) ∧ Derives D (.kind Γ B k)
    | _ => True

theorem RegularCoCases (wf : WellFormed g (Derives D)) :
    IC.Cases D (IC.collect (typing (env := g))) (RegularCo D) := by
  rintro j ⟨r,s⟩ ps ih
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  case coSub => exact ih (0 : Fin 1)
  case coSym =>
    obtain ⟨k,l,r⟩ := ih (0 : Fin 1)
    exact ⟨k,r,l⟩
  case coTrans =>
    obtain ⟨k,l,r⟩ := ih (0 : Fin 2)
    obtain ⟨j,s,t⟩ := ih (1 : Fin 2)
    cases KindRules.unique r s
    exact ⟨k,l,t⟩
  case coRefl => exact ⟨_,ps (0 : Fin 1),ps (0 : Fin 1)⟩
  case coPhantom => exact ⟨_,ps (0 : Fin 2),ps (1 : Fin 2)⟩
  case coAxiom =>
    rename_i p ks q n u m Γ i ts decl
    obtain ⟨l,r⟩ := wf.1 _ _ _ _ decl
    have ok : Derives D (.valid Γ) := ps (.inl (0 : Fin 1))
    have f (j) : Derives D (.kind Γ (ts j) ((typeContext (E := E) ks).types j)) := by
      rw [typeContextTypes]; exact ps (.inr j)
    exact ⟨_,KindRules.subst l ok (supportsTypes ks Γ) f,KindRules.subst r ok (supportsTypes ks Γ) f⟩
  case coVar =>
    rename_i i
    exact ⟨_,kindPropInv ((kindLookup (D := D) (ps (0 : Fin 1))).1 i)⟩
  case coTyCon | coFamily => exact ⟨_,ps (.inl (0 : Fin 2)),ps (.inl (1 : Fin 2))⟩
  case coApp => exact ⟨_,ps (2 : Fin 4),ps (3 : Fin 4)⟩
  case coAll => exact ⟨star,kindAll (ps (1 : Fin 3)),kindAll (ps (2 : Fin 3))⟩
  case coNth =>
    obtain ⟨_,l,r⟩ := ih (0 : Fin 1)
    exact (kindAppsUnique l r).2 _
  case coLeft | coRight => exact ⟨_,ps (1 : Fin 3),ps (2 : Fin 3)⟩
  case coInst =>
    obtain ⟨_,l,r⟩ := ih (0 : Fin 2)
    exact ⟨star,KindRules.inst (kindAllInv l).2 (ps (1 : Fin 2)),KindRules.inst (kindAllInv r).2 (ps (1 : Fin 2))⟩

def RegularTerm (D : IC (Judgment E)) : Judgment E → Prop
    | .has Γ _ A => Derives D (.kind Γ A star)
    | _ => True

theorem RegularTermCases (wf : WellFormed g (Derives D))
    (coRegular : ∀ {n u m} {Γ : Env E n u m} {γ r A B}, Derives D (.coEq Γ γ r A B) →
      ∃ k, Derives D (.kind Γ A k) ∧ Derives D (.kind Γ B k)) :
    IC.Cases D (IC.collect (typing (env := g))) (RegularTerm D) := by
  rintro j ⟨r,s⟩ ps ih
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  case tmVar => exact (kindLookup (D := D) (ps (0 : Fin 1))).2 _
  case tmAbs =>
    have x := ih (0 : Fin 1)
    have a := validTmInv (KindRules.valid x)
    have ok := KindRules.valid a
    have b := KindRules.rename x ok (fun _ _ _ x _ => (x ..).mp) id (fun _ => rfl)
    rw [renameId] at b
    exact kindApp (kindApp (kindConst (rs := [R,R]) ok rfl) a) b
  case tmApp | tmCApp =>
    exact (kindBinInv (k := star) (l := star) (rs := [R,R]) rfl (ih (0 : Fin 2))).2
  case tmTAbs => exact kindAll (ih (0 : Fin 1))
  case tmTApp => exact KindRules.inst (kindAllInv (ih (0 : Fin 2))).2 (ps (1 : Fin 2))
  case tmCAbs =>
    have x := ih (0 : Fin 1)
    have a := validCoInv (KindRules.valid x)
    have ok := KindRules.valid a
    have b := KindRules.rename x ok (fun _ _ c _ _ => (c ..).mp) id (fun _ => rfl)
    rw [renameId] at b
    exact kindApp (kindApp (kindConst (rs := [R,R]) ok rfl) a) b
  case tmData =>
    rename_i decl
    exact KindRules.rename (wf.2.1 _ _ _ _ _ _ decl).1 (ps (0 : Fin 1)) (supportsEmpty _) Fin.elim0 (fun i => nomatch i)
  case tmCase => exact ps (.inl (1 : Fin 2))
  case tmCast =>
    obtain ⟨_,l,r⟩ := coRegular (ps (1 : Fin 2))
    cases KindRules.unique (ih (0 : Fin 2)) l
    exact r
  case tmContra => exact ps (1 : Fin 2)

end

variable {g : Parameter baseSyntax} {n u m : Nat} {Γ : Env baseSyntax n u m}
  {A B : Ty baseSyntax n} {r : Role}

/-- Lemma 25. Both sides of an equality have the same kind. -/
theorem coRegular (wf : PreservationReq g) {γ} (h : Holds g (.coEq Γ γ r A B)) :
    ∃ k, Holds g (.kind Γ A k) ∧ Holds g (.kind Γ B k) := by
  exact (IC.Cases.sum (RegularCoCases (D := (Base g).staticRules) wf) .empty).derive h

/-- Lemma 24. Specify the common kind of both sides in an equality type. -/
theorem coPropKind (wf : PreservationReq g) {γ} (h : Holds g (.coEq Γ γ r A B)) :
    ∃ k, Holds g (.kind Γ (propTy k r A B) star) := by
  obtain ⟨k,a,b⟩ := coRegular wf h
  exact ⟨k,kindApp (kindApp (kindConst (rs := [r,r]) (validOfKind a) rfl) a) b⟩

theorem termRegular (wf : PreservationReq g) {e} (h : Holds g (.has Γ e A)) :
    Holds g (.kind Γ A star) := by
  exact (IC.Cases.sum (RegularTermCases (D := (Base g).staticRules) wf (coRegular wf)) .empty).derive h

end Languages.SystemFC.Base
