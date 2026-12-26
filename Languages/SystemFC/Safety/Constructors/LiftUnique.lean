import Languages.SystemFC.Safety.Substitution.Evidence

/-! Rule priority in Appendix E.1. Ordinary application is unavailable when the type constant
argument rule applies. Evidence uniqueness determines both phantom endpoints. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Role
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} {n u m p l : Nat} {Γ : Env E n u m}
  {σ : Fin p → Fin n ⊕ Co E n u} {t : Ty E p}
  {r : Role} {γ δ : Co E n u}

include g in
private theorem phUnique [StaticFacts D g] {xs ys xs' ys'} (a : liftEndpoints (Derives D) Γ σ xs ys)
    (b : liftEndpoints (Derives D) Γ σ xs' ys') : xs = xs' ∧ ys = ys' := by
  have eq (i) : xs i = xs' i ∧ ys i = ys' i := by
    specialize a i; specialize b i
    generalize σ i = x at a b
    cases x <;> simp only at a b
    · exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact (StaticFacts.coUnique a b).2
  exact ⟨funext fun i => (eq i).1,funext fun i => (eq i).2⟩

omit [Decl E E] in
theorem varNeApps {i : Fin p} {h : TyConst E} {ts : Fin l → Ty E p} :
    tvar i ≠ tyApps h ts := by
  intro eq
  cases l with
  | zero => cases eq
  | succ => rw [appsSucc] at eq; cases eq

theorem atPrefix {h : TyConst E} {ts : Fin l → Ty E p} {rs : Fin l → Role}
    (roles : rolesAt g h rs) (other : Lift g (Derives D) Γ σ (tyApps h ts) R δ) :
    ∃ cs, δ = tyConCo l h cs ∧ ∀ i, Lift g (Derives D) Γ σ (ts i) (rs i) (cs i) := by
  generalize eq : tyApps h ts = x at other
  cases other with
  | variableAt | subVar | unmappedR => exact (varNeApps eq.symm).elim
  | tyConstApp roles' args =>
    obtain ⟨rfl,rfl,he⟩ := appsInj eq
    cases he; cases rolesUnique roles roles'
    exact ⟨_,rfl,args⟩
  | ap _ skip => exact (skip rfl ⟨_,_,_,_,eq.symm,roles⟩).elim
  | forallTy => exact (allNeApps eq.symm).elim
  | famR => exact (familyNeApps eq.symm).elim

theorem liftUnique [StaticFacts D g] (a : Lift g (Derives D) Γ σ t r γ) (b : Lift g (Derives D) Γ σ t r δ) :
    γ = δ := by
  induction a with
  | ph h =>
    cases b with
    | ph h' => obtain ⟨rfl,rfl⟩ := phUnique h h'; rfl
    | variableAt _ skip | ap skip | forallTy skip => exact (skip rfl ⟨_,_,h⟩).elim
  | variableAt i skip eq co =>
    generalize e : (tvar (E := E) i) = x at b
    cases b with
    | ph h => exact (skip rfl ⟨_,_,h⟩).elim
    | variableAt _ _ eq' => cases e; exact Sum.inr.inj (eq.symm.trans eq')
    | subVar _ eq' no =>
      cases e; cases Sum.inr.inj (eq.symm.trans eq')
      exact (no ⟨_,_,co⟩).elim
    | unmappedN _ eq' | unmappedR _ eq' => cases e; cases eq.symm.trans eq'
    | tyConstApp => exact (varNeApps e).elim
    | tyConst | ap | forallTy | fam | famR => cases e
  | subVar i eq no =>
    generalize e : (tvar (E := E) i) = x at b
    cases b with
    | variableAt _ _ eq' co =>
      cases e; cases Sum.inr.inj (eq.symm.trans eq')
      exact (no ⟨_,_,co⟩).elim
    | subVar _ eq' => cases e; cases Sum.inr.inj (eq.symm.trans eq'); rfl
    | unmappedR _ eq' => cases e; cases eq.symm.trans eq'
    | tyConstApp => exact (varNeApps e).elim
    | ap | forallTy | famR => cases e
  | unmappedN i eq =>
    generalize e : (tvar (E := E) i) = x at b
    cases b with
    | variableAt _ _ eq' => cases e; cases eq.symm.trans eq'
    | unmappedN _ eq' => cases e; cases eq.symm.trans eq'; rfl
    | tyConst | ap | forallTy | fam => cases e
  | unmappedR i eq =>
    generalize e : (tvar (E := E) i) = x at b
    cases b with
    | variableAt _ _ eq' | subVar _ eq' => cases e; cases eq.symm.trans eq'
    | unmappedR _ eq' => cases e; cases eq.symm.trans eq'; rfl
    | tyConstApp => exact (varNeApps e).elim
    | ap | forallTy | famR => cases e
  | @tyConst _ _ _ _ p _ h =>
    generalize e : (constant h : Ty E p) = x at b
    cases b <;> try cases e
    cases constInj e; rfl
  | tyConstApp roles _ ih =>
    obtain ⟨_,rfl,args⟩ := atPrefix roles b
    exact congrArg _ (funext fun i => ih i (args i))
  | @ap _ _ _ _ _ _ r x y _ _ skip no _ _ f arg =>
    generalize e : tyapp x y = t at b
    cases b with
    | ph h => exact (skip rfl ⟨_,_,h⟩).elim
    | tyConstApp roles => exact (no rfl ⟨_,_,_,_,e,roles⟩).elim
    | ap _ _ l d =>
      obtain ⟨rfl,rfl⟩ := appInj e
      rw [f l,arg d]
    | variableAt | subVar | unmappedR | unmappedN | tyConst | forallTy | fam | famR => cases e
  | @forallTy _ _ _ _ _ k x _ _ _ skip _ ih =>
    generalize e : all k x = t at b
    cases b with
    | ph h => exact (skip rfl ⟨_,_,h⟩).elim
    | tyConstApp => exact (allNeApps e).elim
    | forallTy _ h =>
      obtain ⟨rfl,rfl⟩ := allInj e
      rw [ih h]
    | variableAt | subVar | unmappedR | unmappedN | tyConst | ap | fam | famR => cases e
  | @fam _ _ _ _ _ _ _ f ts _ _ ih | @famR _ _ _ _ _ _ _ f ts _ _ ih =>
    generalize e : family f ts = t at b
    cases b <;> try cases e
    all_goals
      first
      | exact (familyNeApps e).elim
      | cases (Tree.node.inj e).1
        cases familyInj e
        rename_i args
        rw [funext (fun i => ih i (args i))]

end Languages.SystemFC.Base
