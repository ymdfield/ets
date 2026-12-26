import Languages.SystemFC.Safety.Typing.Formation
import Languages.SystemFC.Safety.Preservation.Uniqueness
import Languages.SystemFC.Safety.Typing.Regularity

/-! Theorem 34. Extract the type of an evaluation context's hole from outer typing. In particular,
add one type variable in a type abstraction hole and reuse all branch derivations in case
analysis. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Judgment Kind Role Guarantees

variable {g : Parameter baseSyntax} {n u m : Nat} {Γ : Env baseSyntax n u m}
  {e x : Tm baseSyntax n u m} {A B : Ty baseSyntax n} {γ : Co baseSyntax n u}

theorem framePreserves : Frames (Base g) (F := Frame baseSyntax) fill := by
  intro i j f c d step ih
  clear step
  cases f <;> intro T h
  case observe => exact ih T h
  case sTAbsCong =>
    obtain ⟨_,rfl,body⟩ := tabsInv (g := g) h
    exact tabsHas (ih _ body)
  case sAppCong =>
    obtain ⟨_,hf,hx⟩ := appInv (g := g) h
    exact appHas (ih _ hf) hx
  case sTAppCong =>
    obtain ⟨_,_,rfl,hf,hx⟩ := tappInv (g := g) h
    exact tappHas (ih _ hf) hx
  case sCAppCong =>
    obtain ⟨_,_,_,_,hf,hx⟩ := cappInv (g := g) h
    exact cappHas (ih _ hf) hx
  case sCastCong =>
    obtain ⟨_,hf,hx⟩ := castInv (g := g) h
    exact castHas (ih _ hf) hx
  case sCaseCong z ks b c' d' n u m Γ A rhs =>
    obtain ⟨eq,hA,p,a,ts,ds,ex,he,hs⟩ := casesInv (g := g) h
    subst T
    refine .apply (.inl ⟨.tmCase n u m z p Γ ks b c' d' ds ts rhs A d a
      ⟨ex,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩,⟨rfl⟩⟩) ?_
    rintro (i | i)
    · exact Fin.cases (ih _ he) (Fin.cases hA (fun j => nomatch j)) i
    · exact (hs i).2.2

theorem preservationOfRoots
    (roots : Roots (Base g) (Root g (Holds g) (Base g).dyn.Final)) :
    Preservation (Base g) := by
  intro i c d A ok step
  suffices Preserves (Base g) i c d from this A ok
  clear A ok
  induction step with
  | root h => exact roots (Or.resolve_right h id)
  | under f s ih =>
    rcases f with f | f
    · exact framePreserves f s ih
    · nomatch f

/- Cast root rules require uniqueness and regularity across all composed rules to match reduction
side conditions against the source derivation. -/
class StaticFacts {E : Syntax} [Decl E E] (D : IC (Judgment E)) (g : outParam (Parameter E)) : Prop where
  unique : ∀ {n u m} {Γ : Env E n u m} {e A B},
    Derives D (.has Γ e A) → Derives D (.has Γ e B) → A = B
  coUnique : ∀ {n u m} {Γ : Env E n u m} {γ r s A B C F},
    Derives D (.coEq Γ γ r A B) → Derives D (.coEq Γ γ s C F) → r = s ∧ A = C ∧ B = F
  regular : WellFormed g (Derives D) → ∀ {n u m} {Γ : Env E n u m} {e A},
    Derives D (.has Γ e A) → Derives D (.kind Γ A star)
  coRegular : WellFormed g (Derives D) → ∀ {n u m} {Γ : Env E n u m} {γ r A B},
    Derives D (.coEq Γ γ r A B) → ∃ k, Derives D (.kind Γ A k) ∧ Derives D (.kind Γ B k)
  cases : ∀ {P}, IC.Cases D (IC.collect (typing (env := g))) P →
    (∀ j, Foreign j → P j) → IC.Cases D D P

instance : StaticFacts (Base g).staticRules g where
  unique := termUnique
  coUnique := coUnique
  regular := fun wf => termRegular wf
  coRegular := fun wf => coRegular wf
  cases := fun a _ => .sum a .empty

theorem coreProjectable {E : Syntax} [decl : Decl E E] {h : TyConst E}
    (nt : ∀ j, h ≠ newTy j) (ext : ∀ a cs, h ≠ (ops ⊕ₛ E).node (.inr a) cs) :
    projectable h := by
  unfold projectable
  induction decl.newtypeHeads with
  | nil => exact nt
  | cons a _ ih => exact ⟨ext a,ih⟩

section
variable {E : Syntax} [Decl E E] {D₀ : IC (Judgment E)} {G : Parameter E} [CoreRules D₀ G]
  {Γ : Env E n u m} {e x : Tm E n u m} {A B : Ty E n} {γ : Co E n u}
include G

theorem transPreserves {δ} (h : Derives D₀ (.has Γ (castTm (castTm e γ) δ) B)) :
    Derives D₀ (.has Γ (castTm e (trans γ δ)) B) := by
  obtain ⟨_,v,r⟩ := castInv h
  obtain ⟨_,t,l⟩ := castInv v
  exact castHas t (coTrans l r)

variable [StaticFacts D₀ G]

theorem pushPreserves {C D} (v : Derives D₀ (.has Γ e (fn C D)))
    (h : Derives D₀ (.has Γ (app (castTm e γ) x) B)) :
    Derives D₀ (.has Γ (castTm (app e (castTm x (sym (nth 1 γ)))) (nth 2 γ)) B) := by
  obtain ⟨_,f,a⟩ := appInv h
  obtain ⟨_,t,co⟩ := castInv f
  cases StaticFacts.unique v t
  obtain ⟨l,r⟩ := coBin (k := star) (l := star) (r := R) rfl (coreProjectable (by intro j e; cases e) (by intro _ _ e; cases e)) co
  exact castHas (appHas v (castHas a (coSym l))) r

theorem tPushPreserves [KindRules D₀] {k C} (v : Derives D₀ (.has Γ e (all k C))) (a : Derives D₀ (.kind Γ A k))
    (h : Derives D₀ (.has Γ (tapp (castTm e γ) A) B)) :
    Derives D₀ (.has Γ (castTm (tapp e A) (inst γ A)) B) := by
  obtain ⟨_,D,rfl,f,a'⟩ := tappInv h
  obtain ⟨_,t,co⟩ := castInv f
  cases StaticFacts.unique v t
  cases KindRules.unique a a'
  exact castHas (tappHas v a) (CoreRules.apply ⟨.coInst _ _ _ Γ γ A R C D k,⟨rfl⟩⟩
    (Fin.cases co (Fin.cases a (fun i => nomatch i))))

theorem cPushPreserves [KindRules D₀] {k r C D T X Y δ} (wf : WellFormed G (Derives D₀))
    (v : Derives D₀ (.has Γ e (bin implies (propTy k r C D) T)))
    (w : Eqn.Witness ⟨k,r,X,Y⟩ (Derives D₀) Γ δ)
    (h : Derives D₀ (.has Γ (capp (castTm e γ) δ) B)) :
    Derives D₀ (.has Γ (castTm (capp e (trans (trans (nth 1 (nth 1 γ)) δ)
      (sym (nth 2 (nth 1 γ))))) (nth 2 γ)) B) := by
  obtain ⟨l,s,U,V,f,a⟩ := cappInv h
  obtain ⟨_,t,co⟩ := castInv f
  cases StaticFacts.unique v t
  obtain ⟨rfl,rfl,rfl⟩ := StaticFacts.coUnique (show Derives D₀ (.coEq Γ δ r X Y) from w.1) a
  have dom := (kindBinInv (k := star) (l := star) (rs := [R,R]) rfl (StaticFacts.regular wf f)).1
  cases KindRules.unique (kindPropInv dom).1 w.2.1
  obtain ⟨domCo,codCo⟩ := coBin (k := star) (l := star) (r := R) rfl (coreProjectable (by intro j e; cases e) (by intro _ _ e; cases e)) co
  obtain ⟨p,q⟩ := coBin (k := k) (l := k) (r := r) rfl (coreProjectable (by intro j e; cases e) (by intro _ _ e; cases e)) domCo
  exact castHas (cappHas v (coTrans (coTrans p a) (coSym q))) codCo

theorem aPushPreserves {k} {v : Tm E (n+1) u m} {δ}
    (wf : WellFormed G (Derives D₀)) (h : Derives D₀ (.has Γ (tabs k (castTm v δ)) B)) :
    Derives D₀ (.has Γ (castTm (tabs k v) (allCo k δ)) B) := by
  obtain ⟨C,rfl,t⟩ := tabsInv h
  obtain ⟨A,w,co⟩ := castInv t
  exact castHas (tabsHas w) (CoreRules.apply ⟨.coAll _ _ _ Γ k δ R A C,⟨rfl⟩⟩
    (Fin.cases co (Fin.cases (StaticFacts.regular wf w) (Fin.cases (StaticFacts.regular wf t) (fun i => nomatch i)))))

end
end Languages.SystemFC.Base
