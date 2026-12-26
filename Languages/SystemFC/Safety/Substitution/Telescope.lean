import Languages.SystemFC.Safety.Substitution.Evidence

/-! Expand branch contexts in type, evidence and term order. Compute the three lookup functions
and show that substitution for the outer environment preserves branch context well-formedness. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind
variable {E : Syntax} {n u m p v w b c d a : Nat}
  {Γ : Env E n u m} {Δ : Env E p v w}
  {σ : Fin n → Ty E p}

abbrev manyTy (Γ : Env E n u m) (ks : Fin b → Kind) :=
  extendMany (F := fun i => Env E i u m) Env.ty Γ ks
abbrev manyCo (Γ : Env E n u m) (qs : Fin c → Eqn E n) :=
  extendMany (F := fun i => Env E n i m) Env.co Γ qs
abbrev manyTm (Γ : Env E n u m) (as : Fin d → Ty E n) :=
  extendMany (F := fun i => Env E n u i) Env.tm Γ as
abbrev block (Γ : Env E n u m) (ks : Fin b → Kind)
    (qs : Fin c → Eqn E (n+b)) (as : Fin d → Ty E (n+b)) :=
  manyTm (manyCo (manyTy Γ ks) qs) as

variable (Γ : Env E n u m) (ks : Fin b → Kind)
  (qs : Fin c → Eqn E (n+b)) (as : Fin d → Ty E (n+b))

private theorem joinZero {α} (x : Fin n → α) (y : Fin 0 → α) : joinVec x y = x := by
  funext i; unfold joinVec; erw [Fin.addCases_left]

private theorem joinSucc {α} (x : Fin n → α) (y : Fin (b+1) → α) :
    joinVec x y = snoc (joinVec x (fun i : Fin b => y i.castSucc)) (y (Fin.last b)) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [joinVec,Fin.addCases_left]
    erw [snoc_castSucc (i := i.castAdd b),joinVec,Fin.addCases_left]
  | right i =>
    rw [joinVec,Fin.addCases_right]
    cases i using Fin.lastCases with
    | last => erw [snoc_last]
    | cast i => erw [snoc_castSucc (i := i.natAdd n),joinVec,Fin.addCases_right]

theorem blockTypes :
    (block Γ ks qs as).types = joinVec Γ.types ks := by
  induction d with
  | succ d ih => exact ih _
  | zero =>
    induction c with
    | succ c ih => exact ih _
    | zero =>
      induction b with
      | zero => exact (joinZero _ _).symm
      | succ b ih =>
        rw [joinSucc]
        exact congrArg (fun x => snoc x (ks (Fin.last b)))
          (ih (fun i => ks i.castSucc) Fin.elim0 Fin.elim0)

theorem renameTwice {l} (f : Fin n → Fin p) (h : Fin p → Fin l) (A : Ty E n) :
    renameTy h (renameTy f A) = renameTy (fun i => h (f i)) A := by
  rw [renameAsSubst,renameAsSubst,substComp,renameAsSubst]; rfl

theorem blockCos :
    (block Γ ks qs as).cos =
      joinVec (fun i => (Γ.cos i).map (renameTy (Fin.castAdd b))) qs := by
  induction d with
  | succ d ih => exact ih _
  | zero =>
    induction c with
    | succ c ih =>
      rw [joinSucc]
      exact congrArg (fun x => snoc x (qs (Fin.last c))) (ih (fun i => qs i.castSucc))
    | zero =>
      rw [joinZero]
      change (manyTy Γ ks).cos = _
      clear qs as
      induction b with
      | zero =>
        funext i
        change Γ.cos i = (Γ.cos i).map (renameTy id)
        simp only [Eqn.map,renameId]
      | succ b ih =>
        unfold manyTy at *
        rw [extendMany,Env.cos,ih]
        simp only [Eqn.map,renameTwice]; rfl

theorem blockTerms :
    (block Γ ks qs as).terms =
      joinVec (fun i => renameTy (Fin.castAdd b) (Γ.terms i)) as := by
  induction d with
  | succ d ih =>
    rw [joinSucc]
    exact congrArg (fun x => snoc x (as (Fin.last d))) (ih (fun i => as i.castSucc))
  | zero =>
    rw [joinZero]
    change (manyCo (manyTy Γ ks) qs).terms = _
    clear as
    induction c with
    | succ c ih => exact ih _
    | zero =>
      change (manyTy Γ ks).terms = _
      clear qs
      induction b with
      | zero => exact funext fun i => (renameId (Γ.terms i)).symm
      | succ b ih =>
        unfold manyTy at *
        rw [extendMany,Env.terms,ih]
        simp only [renameTwice]; rfl

variable {Γ ks qs as}

theorem upManyWeak (σ : Fin n → Ty E p) (b : Nat) (A : Ty E n) :
    substTy (upTy σ b) (renameTy (Fin.castAdd b) A) =
      renameTy (Fin.castAdd b) (substTy σ A) := by
  simp only [renameAsSubst,substComp]
  congr 1
  funext i
  change upTy σ b (i.castAdd b) = _
  rw [upTy,joinVec,Fin.addCases_left,renameAsSubst]

theorem substProp {k r} (σ : Fin n → Ty E p) (A B : Ty E n) :
    substTy σ (propTy k r A B) = propTy k r (substTy σ A) (substTy σ B) := by
  simp only [propTy,bin,substApp,substConstant]

theorem branchSubst (σ : Fin n → Ty E p) (ts : Fin a → Ty E n)
    (A : Ty E (a+b)) :
    substTy (upTy σ b) (substTy (upTy ts b) A) =
      substTy (upTy (fun i => substTy σ (ts i)) b) A := by
  rw [substComp]
  congr 1
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [upTy,joinVec,Fin.addCases_left]
    exact upManyWeak σ b _
  | right i =>
    simp only [upTy,joinVec,Fin.addCases_right]
    change upTy σ b (i.natAdd n) = _
    rw [upTy,joinVec,Fin.addCases_right]


theorem blockSupports (Γ : Env E n u m) (ks : Fin b → Kind)
    (qs : Fin c → Eqn E (n+b)) (as : Fin d → Ty E (n+b)) :
    Supports Γ (block Γ ks qs as) ∧ Supports (block Γ ks qs as) Γ := by
  suffices eq : ∀ (P : ∀ {i j k}, Env E i j k → Prop),
      (∀ {i j k} (Ξ : Env E i j k) l, P (.ty Ξ l) ↔ P Ξ) →
      (∀ {i j k} (Ξ : Env E i j k) q, P (.co Ξ q) ↔ P Ξ) →
      (∀ {i j k} (Ξ : Env E i j k) a, P (.tm Ξ a) ↔ P Ξ) →
      (P (block Γ ks qs as) ↔ P Γ) from
    ⟨fun P t c x _ => (eq P t c x).mpr,fun P t c x _ => (eq P t c x).mp⟩
  intro P t co x
  induction d with
  | succ d ih => exact (x ..).trans (ih _)
  | zero =>
    induction c with
    | succ c ih => exact (co ..).trans (ih _)
    | zero =>
      change P (manyTy Γ ks) ↔ P Γ
      clear as qs
      induction b with
      | zero => rfl
      | succ b ih => exact (t ..).trans (ih _)

/-- Correspondence of local declarations for term substitution. Lift the correspondence under
binders and apply the same substitution to types and equality evidence. -/
class SubstRules (D : IC (Judgment E)) where
  stores : ∀ {n u m p v w}, Env E n u m → Env E p v w → (Fin n → Ty E p) → Prop
  lift : ∀ {n u m p v w b c d} {Γ : Env E n u m} {Δ : Env E p v w} {σ}
    {ks : Fin b → Kind} {qs : Fin c → Eqn E (n+b)} {as : Fin d → Ty E (n+b)}
    {qs' : Fin c → Eqn E (p+b)} {as' : Fin d → Ty E (p+b)},
    stores Γ Δ σ → stores (block Γ ks qs as) (block Δ ks qs' as') (upTy σ b)
  kind : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w} {σ},
    stores Γ Δ σ → ∀ {i j k a x y} {Ξ : Env E i j k} {Ω : Env E a x y} {A l} {τ : Fin i → Ty E a},
      Supports Ξ Γ → Supports Δ Ω → Derives D (.kind Ξ A l) → Derives D (.valid Ω) →
      (∀ z, Derives D (.kind Ω (τ z) (Ξ.types z))) → Derives D (.kind Ω (substTy τ A) l)
  co : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w} {σ} {τ : Fin u → Co E p v} {γ r A B},
    stores Γ Δ σ → Derives D (.coEq Γ γ r A B) → Derives D (.valid Δ) →
    (∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) →
    (∀ i, Derives D (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs))) →
    Derives D (.coEq Δ (substCo σ τ γ) r (substTy σ A) (substTy σ B))
  valid : ∀ {n u m} {Γ : Env E n u m} {e A}, Derives D (.has Γ e A) → Derives D (.valid Γ)
  coRename : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w} {γ r A B},
    Derives D (.coEq Γ γ r A B) → Derives D (.valid Δ) → Supports Γ Δ →
    ∀ (ρ : Fin n → Fin p) (ι : Fin u → Fin v), (∀ i, Δ.types (ρ i) = Γ.types i) →
    (∀ i, Δ.cos (ι i) = (Γ.cos i).map (renameTy ρ)) →
    Derives D (.coEq Δ (SystemFC.renameCo ρ ι γ) r (renameTy ρ A) (renameTy ρ B))

instance {g : Parameter baseSyntax} : SubstRules (Base g).staticRules where
  stores := fun _ _ _ => True
  lift := fun _ => trivial
  kind := fun _ => fun _ _ a ok f => kindSubst a ok f
  co := fun _ a ok f cs => coSubst a ok f cs
  valid := validOfHas
  coRename := fun h ok _ => coRename h ok

variable [Decl E E] {D : IC (Judgment E)} {g : Parameter E} [CoreRules D g] [KindRules D]
include g

theorem blockKinds {qs' : Fin c → Eqn E (p+b)} {as' : Fin d → Ty E (p+b)}
    (ok : Derives D (.valid (block Δ ks qs' as')))
    (f : ∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) :
    ∀ i, Derives D (.kind (block Δ ks qs' as') (upTy σ b i) ((block Γ ks qs as).types i)) := by
  intro i
  rw [blockTypes]
  cases i using Fin.addCases with
  | left i =>
    simp only [upTy,joinVec,Fin.addCases_left]
    apply KindRules.rename (f i) ok (blockSupports _ _ _ _).1
    intro j; rw [blockTypes,joinVec,Fin.addCases_left]
  | right i =>
    have h := kindVar ok (i.natAdd p)
    simp only [upTy,blockTypes,joinVec,Fin.addCases_right] at h ⊢
    exact h

theorem blockValid
    (move : ∀ {i j k a x y} {Ξ : Env E i j k} {Ω : Env E a x y} {A l} {τ : Fin i → Ty E a},
      Supports Ξ Γ → Supports Δ Ω → Derives D (.kind Ξ A l) → Derives D (.valid Ω) →
      (∀ z, Derives D (.kind Ω (τ z) (Ξ.types z))) → Derives D (.kind Ω (substTy τ A) l))
    (src : Derives D (.valid (block Γ ks qs as)))
    (ok : Derives D (.valid Δ)) (f : ∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) :
    Derives D (.valid (block Δ ks (fun i => (qs i).map (substTy (upTy σ b)))
      (fun i => substTy (upTy σ b) (as i)))) := by
  induction d with
  | succ d ih =>
    have a : Derives D (.kind (block Γ ks qs (fun i : Fin d => as i.castSucc)) (as (Fin.last d)) star) :=
      validTmInv src
    have prev := ih (KindRules.valid a)
    exact validTm (move (blockSupports _ _ _ _).2 (blockSupports _ _ _ _).1 a prev (blockKinds prev f))
  | zero =>
    induction c with
    | succ c ih =>
      have q : Derives D (.kind (block Γ ks (fun i : Fin c => qs i.castSucc) as) (qs (Fin.last c)).ty star) :=
        validCoInv src
      have prev := ih (KindRules.valid q)
      have h := move (blockSupports _ _ _ _).2 (blockSupports _ _ _ _).1 q prev (blockKinds prev f)
      rw [Eqn.ty,substProp] at h
      exact validCo (q := (qs (Fin.last c)).map (substTy (upTy σ b))) h
    | zero =>
      change Derives D (.valid (manyTy Δ ks))
      clear src qs as
      induction b with
      | zero => exact ok
      | succ b ih => exact validTy (ih (ks := fun i : Fin b => ks i.castSucc)) _

omit [KindRules D] in
theorem blockEvidence [SubstRules D] {qs' : Fin c → Eqn E (p+b)} {as' : Fin d → Ty E (p+b)}
    {τ : Fin u → Co E p v} (ok : Derives D (.valid (block Δ ks qs' as')))
    (cs : ∀ i, Derives D (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs)))
    (eq : ∀ i, qs' i = (qs i).map (substTy (upTy σ b))) :
    ∀ i, let q := (block Γ ks qs as).cos i
         Derives D (.coEq (block Δ ks qs' as') (upCo τ b c i) q.r
           (substTy (upTy σ b) q.lhs) (substTy (upTy σ b) q.rhs)) := by
  intro i
  rw [blockCos]
  cases i using Fin.addCases with
  | left i =>
    simp only [upCo,joinVec,Fin.addCases_left,Eqn.map,upManyWeak]
    apply SubstRules.coRename (cs i) ok (blockSupports _ _ _ _).1
    · intro j; rw [blockTypes,joinVec,Fin.addCases_left]
    · intro j; rw [blockCos,joinVec,Fin.addCases_left]
  | right i =>
    have h := coVar ok (i.natAdd v)
    simp only [upCo,blockCos,joinVec,Fin.addCases_right,eq,Eqn.map] at h ⊢
    exact h

end Languages.SystemFC.Base
