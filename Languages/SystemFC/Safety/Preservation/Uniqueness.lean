import Languages.SystemFC.Safety.Rewriting.Rewrite

/-! Lemmas 28 and 29. Cast-pushing side conditions and typing of the unreduced term are
independent inputs. Compare types from two derivations for the same evidence or term. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Role Judgment

variable {n u m : Nat}
section
variable {E : Syntax} [Decl E E] {g : Parameter E} {R : IC (Judgment E)} [CoreRules R g]
  {Γ : Env E n u m} {A : Ty E n}
include g

def UniqueCo (R : IC (Judgment E)) : Judgment E → Prop
  | .coEq Γ γ r A B => ∀ δ s C D, γ = δ → Derives R (.coEq Γ δ s C D) →
    r = s ∧ A = C ∧ B = D
  | _ => True

/-- Identify the other rule by outermost syntax and apply induction hypotheses only to
corresponding children. -/
theorem uniqueCoCases : IC.Cases R (IC.collect (typing (env := g))) (UniqueCo R) := by
  rintro j ⟨rule,shape⟩ ps ih
  clear ps
  cases rule <;> rcases shape with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals
    intro δ s C D same other
    obtain ⟨⟨r',s'⟩,qs⟩ := CoreRules.invert other (by rw [← same]; exact fun bad => bad)
    cases r' <;> rcases s' with ⟨eq⟩ <;> cases eq <;> try cases (Tree.node.inj same).1
  case coVar => exact ⟨rfl,rfl,rfl⟩
  case coSub | coSym =>
    have eq := unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    obtain ⟨roles,rfl,rfl⟩ := ih (0 : Fin 1) _ _ _ _ eq (qs (0 : Fin 1))
    cases roles
    exact ⟨rfl,rfl,rfl⟩
  case coRefl =>
    cases unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    exact ⟨rfl,rfl,rfl⟩
  case coLeft | coRight =>
    have eq := unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    obtain ⟨_,e,f⟩ := ih (0 : Fin 3) _ _ _ _ eq (qs (0 : Fin 3))
    obtain ⟨rfl,rfl⟩ := appInj e
    obtain ⟨rfl,rfl⟩ := appInj f
    exact ⟨rfl,rfl,rfl⟩
  case coPhantom =>
    have cs := eq_of_heq (Tree.node.inj same).2
    cases unScope (congrFun cs true)
    cases unScope (congrFun cs false)
    exact ⟨rfl,rfl,rfl⟩
  case coTrans =>
    have cs := eq_of_heq (Tree.node.inj same).2
    obtain ⟨rfl,rfl,rfl⟩ := ih (0 : Fin 2) _ _ _ _ (unScope (congrFun cs true)) (qs (0 : Fin 2))
    obtain ⟨_,_,rfl⟩ := ih (1 : Fin 2) _ _ _ _ (unScope (congrFun cs false)) (qs (1 : Fin 2))
    exact ⟨rfl,rfl,rfl⟩
  case coApp =>
    have cs := eq_of_heq (Tree.node.inj same).2
    obtain ⟨rfl,rfl,rfl⟩ := ih (0 : Fin 4) _ _ _ _ (unScope (congrFun cs true)) (qs (0 : Fin 4))
    obtain ⟨_,rfl,rfl⟩ := ih (1 : Fin 4) _ _ _ _ (unScope (congrFun cs false)) (qs (1 : Fin 4))
    exact ⟨rfl,rfl,rfl⟩
  case coAll =>
    have eq := unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    obtain ⟨rfl,rfl,rfl⟩ := ih (0 : Fin 3) _ _ _ _ eq (qs (0 : Fin 3))
    exact ⟨rfl,rfl,rfl⟩
  case coInst =>
    have cs := eq_of_heq (Tree.node.inj same).2
    cases unScope (congrFun cs false)
    obtain ⟨rfl,e,f⟩ := ih (0 : Fin 2) _ _ _ _ (unScope (congrFun cs true)) (qs (0 : Fin 2))
    obtain ⟨rfl,rfl⟩ := allInj e
    cases (allInj f).2
    exact ⟨rfl,rfl,rfl⟩
  case coNth =>
    have eq := unScope (congrFun (eq_of_heq (Tree.node.inj same).2) ())
    obtain ⟨_,e,f⟩ := ih (0 : Fin 1) _ _ _ _ eq (qs (0 : Fin 1))
    obtain ⟨rfl,rfl,he⟩ := appsInj e
    cases he
    cases (appsEq f).2
    rename_i roles _ _ _ _ roles'
    cases rolesUnique roles.1 roles'.1
    have idx := Op.nth.inj (Sum.inl.inj (Sum.inr.inj (Tree.node.inj same).1))
    cases Fin.ext (Nat.succ.inj (congrArg Subtype.val idx))
    exact ⟨rfl,rfl,rfl⟩
  case coAxiom =>
    rename_i decl _ _ _ decl'
    cases decl.symm.trans decl'
    cases funext (fun i => unScope (congrFun (eq_of_heq (Tree.node.inj same).2) i))
    exact ⟨rfl,rfl,rfl⟩
  case coTyCon =>
    have cs := eq_of_heq (Tree.node.inj same).2
    cases unScope (congrFun cs (.inl ()))
    have eq := fun i => ih (.inr i) _ _ _ _ (unScope (congrFun cs (.inr i))) (qs (.inr i))
    cases funext (fun i => (eq i).2.1)
    cases funext (fun i => (eq i).2.2)
    exact ⟨rfl,rfl,rfl⟩
  case coFamily =>
    have cs := eq_of_heq (Tree.node.inj same).2
    have eq := fun i => ih (.inr i) _ _ _ _ (unScope (congrFun cs i)) (qs (.inr i))
    cases funext (fun i => (eq i).2.1)
    cases funext (fun i => (eq i).2.2)
    exact ⟨rfl,rfl,rfl⟩

theorem dataInv {i} (h : Derives R (.has Γ (dataCon i) A)) :
    ∃ p b c d, ∃ s : KDecl E p b c d,
      g.constructors i = some ⟨p,b,c,d,s⟩ ∧ A = renameTy Fin.elim0 s.ty := by
  obtain ⟨⟨r,s⟩,ps⟩ := CoreRules.invert h (fun bad => bad)
  cases r <;> rcases s with ⟨e⟩ <;> cases e
  rename_i decl
  exact ⟨_,_,_,_,_,decl,rfl⟩

def UniqueTerm (R : IC (Judgment E)) : Judgment E → Prop
  | .has Γ e A => ∀ B, Derives R (.has Γ e B) → A = B
  | .extra Γ z A => ∀ B, Derives R (.extra Γ z B) → A = B
  | _ => True

theorem uniqueTermCases (coUnique : ∀ {n u m} {Γ : Env E n u m} {γ r A B s C D},
    Derives R (.coEq Γ γ r A B) → Derives R (.coEq Γ γ s C D) → r = s ∧ A = C ∧ B = D) :
    IC.Cases R (IC.collect (typing (env := g))) (UniqueTerm R) := by
  rintro j ⟨r,s⟩ ps ih
  cases r <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals intro B other
  case tmVar =>
    obtain ⟨⟨r,s⟩,qs⟩ := CoreRules.invert other (fun bad => bad)
    cases r <;> rcases s with ⟨eq⟩ <;> cases eq
    rfl
  case tmAbs =>
    obtain ⟨_,rfl,body⟩ := lamInv other
    rw [ih (0 : Fin 1) _ body]
  case tmApp =>
    obtain ⟨_,hf,_⟩ := appInv other
    exact (binInj (ih (0 : Fin 2) _ hf)).2.2
  case tmTAbs =>
    obtain ⟨_,rfl,body⟩ := tabsInv other
    rw [ih (0 : Fin 1) _ body]
  case tmTApp =>
    obtain ⟨_,_,rfl,hf,_⟩ := tappInv other
    rw [(allInj (ih (0 : Fin 2) _ hf)).2]
  case tmCAbs =>
    obtain ⟨_,rfl,body⟩ := cabsInv other
    rw [ih (0 : Fin 1) _ body]
  case tmCApp =>
    obtain ⟨_,_,_,_,hf,_⟩ := cappInv other
    exact (binInj (ih (0 : Fin 2) _ hf)).2.2
  case tmData =>
    rename_i decl
    obtain ⟨_,_,_,_,_,decl',rfl⟩ := dataInv other
    cases decl.symm.trans decl'
    rfl
  case tmCase => exact (casesInv other).1.symm
  case tmCast =>
    obtain ⟨_,_,co⟩ := castInv other
    exact (coUnique (ps (1 : Fin 2)) co).2.2
  case tmContra =>
    rename_i γ T _ _ _
    replace other := CoreRules.invert other (fun bad => bad)
    generalize eq : contra (renameCo Fin.elim0 Fin.elim0 γ) T = t at other
    obtain ⟨⟨r,s⟩,qs⟩ := other
    cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try cases eq
    exact unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) false)

end
variable {g : Parameter baseSyntax} {Γ : Env baseSyntax n u m}
  {A B C D : Ty baseSyntax n} {γ : Co baseSyntax n u} {r s : Role}

theorem coUnique (h : Holds g (.coEq Γ γ r A B)) (h' : Holds g (.coEq Γ γ s C D)) :
    r = s ∧ A = C ∧ B = D :=
  (IC.Cases.sum (uniqueCoCases (R := (Base g).staticRules)) .empty).derive h _ _ _ _ rfl h'

theorem termUnique {e} (h : Holds g (.has Γ e A)) (h' : Holds g (.has Γ e B)) : A = B :=
  (IC.Cases.sum (uniqueTermCases (R := (Base g).staticRules) coUnique) .empty).derive h B h'

end Languages.SystemFC.Base
