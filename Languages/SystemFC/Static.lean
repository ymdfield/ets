import Languages.SystemFC.Environment

/-! Figures 5 and 7, Appendix A.2. `Rule` specifies rule arguments and side conditions. Interpret
premises of `typing` in `Derives` for the extended system. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role

inductive Judgment (E : Syntax) where
  | valid (Γ : Env E n u m)
  | kind (Γ : Env E n u m) (A : Ty E n) (k : Kind)
  | coEq (Γ : Env E n u m) (g : Co E n u) (r : Role) (A B : Ty E n)
  | has (Γ : Env E n u m) (x : Tm E n u m) (A : Ty E n)
  | roleOf (Ω : Fin n → Option Role) (A : Ty E n) (r : Role)
  | extra (Γ : Env E n u m) (goal : Subject E n u m) (A : Ty E n)
open Judgment

variable {E : Syntax} [Decl E E]

inductive Rule (env : Parameter E) where
  | ctxEmpty
  | ctxT (n u m : Nat) (Γ : Env E n u m) (k : Kind)
  | ctxC (n u m : Nat) (Γ : Env E n u m) (k : Kind) (r : Role) (A B : Ty E n)
  | ctxM (n u m : Nat) (Γ : Env E n u m) (A : Ty E n)
  | tyVar (n u m : Nat) (Γ : Env E n u m) (i : Fin n)
  | tyApp (n u m : Nat) (Γ : Env E n u m) (f x : Ty E n) (b a : Kind)
  | tyConst (n u m : Nat) (Γ : Env E n u m) (h : TyConst E) (k : Kind) (rs : List Role)
    (_ : (info env h = some (k, rs)))
  | tyForall (n u m : Nat) (Γ : Env E n u m) (k : Kind) (A : Ty E (n + 1))
  | tyFam (p : Nat) (ks : Fin p → Kind) (n u m : Nat) (Γ : Env E n u m) (f : Symbol (.family p))
    (xs : Fin p → Ty E n) (k : Kind) (_ : (env.families f = some (ks, k)))
  | coSub (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (A B : Ty E n)
  | coSym (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (r : Role) (B A : Ty E n)
  | coTrans (n u m : Nat) (Γ : Env E n u m) (g h : Co E n u) (r : Role) (A C : Ty E n) (B : Ty E n)
  | coRefl (n u m : Nat) (Γ : Env E n u m) (A : Ty E n) (k : Kind)
  | coPhantom (n u m : Nat) (Γ : Env E n u m) (A B : Ty E n) (k : Kind)
  | coAxiom (p : Nat) (ks : Fin p → Kind) (q : Eqn E p) (n u m : Nat)
    (Γ : Env E n u m) (a : Symbol (.axiomName p)) (ts : Fin p → Ty E n)
    (_ : (env.axioms a = some (ks, q)))
  | coVar (n u m : Nat) (Γ : Env E n u m) (i : Fin u)
  | coTyCon (p : Nat) (rs : Fin p → Role) (n u m : Nat) (Γ : Env E n u m) (h : TyConst E)
    (gs : Fin p → Co E n u) (xs : Fin p → Ty E n) (ys : Fin p → Ty E n) (k : Kind)
    (_ : (rolesAt env h rs))
  | coApp (n u m : Nat) (Γ : Env E n u m) (g h : Co E n u) (r : Role) (A C : Ty E n)
    (B D : Ty E n) (k : Kind)
  | coFamily (p : Nat) (n u m : Nat) (Γ : Env E n u m) (f : Symbol (.family p)) (gs : Fin p → Co E n u)
    (xs : Fin p → Ty E n) (ys : Fin p → Ty E n) (k : Kind)
  | coAll (n u m : Nat) (Γ : Env E n u m) (k : Kind) (g : Co E (n + 1) u) (r : Role) (A : Ty E (n + 1))
    (B : Ty E (n + 1))
  | coNth (p : Nat) (rs : Fin p → Role) (i : Fin p) (n u m : Nat) (Γ : Env E n u m) (g : Co E n u)
    (xs : Fin p → Ty E n) (ys : Fin p → Ty E n) (h : TyConst E)
    (_ : (rolesAt env h rs ∧ projectable h))
  | coLeft (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (A C : Ty E n) (B D : Ty E n) (k : Kind)
  | coRight (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (B D : Ty E n) (A C : Ty E n) (k : Kind)
  | coInst (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (T : Ty E n) (r : Role) (A : Ty E (n + 1))
    (B : Ty E (n + 1)) (k : Kind)
  | roleVar (n : Nat) (Ω : Fin n → Option Role) (i : Fin n) (r : Role)
    (_ : ∃ s, Ω i = some s ∧ s.Subrole r)
  | roleTyCon (p : Nat) (rs : Fin p → Role) (n : Nat) (Ω : Fin n → Option Role) (h : TyConst E)
    (xs : Fin p → Ty E n) (_ : (rolesAt env h rs))
  | roleConst (n : Nat) (Ω : Fin n → Option Role) (h : TyConst E)
  | roleApp (n : Nat) (Ω : Fin n → Option Role) (A B : Ty E n) (r : Role)
  | roleAll (n : Nat) (Ω : Fin n → Option Role) (k : Kind) (A : Ty E (n + 1)) (r : Role)
  | roleFam (p n : Nat) (Ω : Fin n → Option Role) (f : Symbol (.family p))
    (xs : Fin p → Ty E n) (r : Role)
  | rolePhantom (n : Nat) (Ω : Fin n → Option Role) (A : Ty E n)
  | tmVar (n u m : Nat) (Γ : Env E n u m) (i : Fin m)
  | tmAbs (n u m : Nat) (Γ : Env E n u m) (A : Ty E n) (x : Tm E n u (m + 1)) (B : Ty E n)
  | tmApp (n u m : Nat) (Γ : Env E n u m) (f x : Tm E n u m) (B A : Ty E n)
  | tmTAbs (n u m : Nat) (Γ : Env E n u m) (k : Kind) (e : Tm E (n + 1) u m) (A : Ty E (n + 1))
  | tmTApp (n u m : Nat) (Γ : Env E n u m) (e : Tm E n u m) (B : Ty E n) (A : Ty E (n + 1)) (k : Kind)
  | tmCAbs (n u m : Nat) (Γ : Env E n u m) (k : Kind) (r : Role) (A B : Ty E n) (e : Tm E n (u + 1) m)
    (T : Ty E n)
  | tmCApp (n u m : Nat) (Γ : Env E n u m) (e : Tm E n u m) (g : Co E n u) (T : Ty E n)
    (k : Kind) (r : Role) (A B : Ty E n)
  | tmData (p b c d : Nat) (s : KDecl E p b c d) (n u m : Nat)
    (Γ : Env E n u m) (i : Symbol Space.constructor) (_ : (env.constructors i = some ⟨p, b, c, d, s⟩))
  | tmCase (n u m z p : Nat) (Γ : Env E n u m) (ks : Alternatives z) (b c d : Fin z → Nat)
    (ds : ∀ i, KDecl E p (b i) (c i) (d i)) (ts : Fin p → Ty E n) (rhs : ∀ i, Tm E (n + b i) (u + c i) (m + d i))
    (A : Ty E n) (e : Tm E n u m) (a : Symbol Space.dataType) (_ :
      (exhaustive env a ks ∧ ∀ i, (ds i).parent = a ∧ env.constructors (ks.val i) = some ⟨p, b i, c i, d i, ds i⟩))
  | tmCast (n u m : Nat) (Γ : Env E n u m) (e : Tm E n u m) (g : Co E n u) (B A : Ty E n)
  | tmContra (n u m : Nat) (Γ : Env E n u m) (g : Co E 0 0) (A : Ty E n) (h : TyConst E)
    (j : TyConst E) (_ : (h ≠ j))

def typing {env : Parameter E} : Rule env → IC (Judgment E)
  | .ctxEmpty => [] ─── valid Env.empty
  | .ctxT _ _ _ Γ k => [valid Γ] ─── valid (Env.ty Γ k)
  | .ctxC _ _ _ Γ k r A B => [kind Γ (propTy k r A B) star] ─── valid (Env.co Γ ⟨k,r,A,B⟩)
  | .ctxM _ _ _ Γ A => [kind Γ A star] ─── valid (Env.tm Γ A)
  | .tyVar _ _ _ Γ i => [valid Γ] ─── kind Γ (tvar i) (Γ.types i)
  | .tyApp _ _ _ Γ f x b a => [kind Γ f (.arr a b), kind Γ x a] ─── kind Γ (tyapp f x) b
  | .tyConst _ _ _ Γ h k _ _ => [valid Γ] ─── kind Γ (constant h) k
  | .tyForall _ _ _ Γ k A => [kind (Env.ty Γ k) A star] ─── kind Γ (all k A) star
  | .tyFam p ks _ _ _ Γ f xs k _ =>
    IC.inferEach ((IC.positions [valid Γ]).append
      ⟨Fin p, fun i => kind Γ (xs i) (ks i)⟩)
      (kind Γ (family f xs) k)
  | .coSub _ _ _ Γ g A B => [coEq Γ g N A B] ─── coEq Γ (sub g) R A B
  | .coSym _ _ _ Γ g r B A => [coEq Γ g r A B] ─── coEq Γ (sym g) r B A
  | .coTrans _ _ _ Γ g h r A C B => [coEq Γ g r A B, coEq Γ h r B C] ─── coEq Γ (trans g h) r A C
  | .coRefl _ _ _ Γ A k => [kind Γ A k] ─── coEq Γ (refl A) N A A
  | .coPhantom _ _ _ Γ A B k => [kind Γ A k, kind Γ B k] ─── coEq Γ (phantom A B) P A B
  | .coAxiom p ks q _ _ _ Γ a ts _ =>
    IC.inferEach ((IC.positions [valid Γ]).append
      ⟨Fin p, fun i => kind Γ (ts i) (ks i)⟩)
      (coEq Γ (axiomCo a ts) q.r (substTy ts q.lhs) (substTy ts q.rhs))
  | .coVar _ _ _ Γ i => [valid Γ] ─── coEq Γ (cvar i) (Γ.cos i).r (Γ.cos i).lhs (Γ.cos i).rhs
  | .coTyCon p rs _ _ _ Γ h gs xs ys k _ =>
    IC.inferEach ((IC.positions [kind Γ (tyApps h xs) k, kind Γ (tyApps h ys) k]).append
      ⟨Fin p, fun i => coEq Γ (gs i) (rs i) (xs i) (ys i)⟩)
      (coEq Γ (tyConCo p h gs) R (tyApps h xs) (tyApps h ys))
  | .coApp _ _ _ Γ g h r A C B D k =>
    [coEq Γ g r A B, coEq Γ h N C D, kind Γ (tyapp A C) k, kind Γ (tyapp B D) k] ───
      coEq Γ (appCo g h) r (tyapp A C) (tyapp B D)
  | .coFamily p _ _ _ Γ f gs xs ys k =>
    IC.inferEach ((IC.positions [kind Γ (family f xs) k, kind Γ (family f ys) k]).append
      ⟨Fin p, fun i => coEq Γ (gs i) N (xs i) (ys i)⟩)
      (coEq Γ (familyCo f gs) N (family f xs) (family f ys))
  | .coAll _ _ _ Γ k g r A B =>
    let Δ := Env.ty Γ k
    [coEq Δ g r A B, kind Δ A star, kind Δ B star] ─── coEq Γ (allCo k g) r (all k A) (all k B)
  | .coNth _ rs i _ _ _ Γ g xs ys h _ =>
    [coEq Γ g R (tyApps h xs) (tyApps h ys)] ─── coEq Γ (nth (i.val + 1) g) (rs i) (xs i) (ys i)
  | .coLeft _ _ _ Γ g A C B D k =>
    [coEq Γ g N (tyapp A B) (tyapp C D), kind Γ A k, kind Γ C k] ─── coEq Γ (left g) N A C
  | .coRight _ _ _ Γ g B D A C k =>
    [coEq Γ g N (tyapp A B) (tyapp C D), kind Γ B k, kind Γ D k] ─── coEq Γ (right g) N B D
  | .coInst _ _ _ Γ g T r A B k =>
    [coEq Γ g r (all k A) (all k B), kind Γ T k] ───
      coEq Γ (inst g T) r (substTy (snoc tvar T) A) (substTy (snoc tvar T) B)
  | .roleVar _ Ω i r _ => [] ─── roleOf Ω (tvar i) r
  | .roleTyCon p rs _ Ω h xs _ =>
    IC.inferEach ⟨Fin p, fun i => roleOf Ω (xs i) (rs i)⟩
      (roleOf Ω (tyApps h xs) R)
  | .roleConst _ Ω h => [] ─── roleOf Ω (constant h) N
  | .roleApp _ Ω A B r => [roleOf Ω A r, roleOf Ω B N] ─── roleOf Ω (tyapp A B) r
  | .roleAll _ Ω k A r => [roleOf (snoc Ω (some N)) A r] ─── roleOf Ω (all k A) r
  | .roleFam p _ Ω f xs r =>
    IC.inferEach ⟨Fin p, fun i => roleOf Ω (xs i) N⟩
      (roleOf Ω (family f xs) r)
  | .rolePhantom _ Ω A => [] ─── roleOf Ω A P
  | .tmVar _ _ _ Γ i => [valid Γ] ─── has Γ (var i) (Γ.terms i)
  | .tmAbs _ _ _ Γ A x B => [has (Env.tm Γ A) x B] ─── has Γ (lam A x) (fn A B)
  | .tmApp _ _ _ Γ f x B A => [has Γ f (fn A B), has Γ x A] ─── has Γ (app f x) B
  | .tmTAbs _ _ _ Γ k e A => [has (Env.ty Γ k) e A] ─── has Γ (tabs k e) (all k A)
  | .tmTApp _ _ _ Γ e B A k =>
    [has Γ e (all k A), kind Γ B k] ─── has Γ (tapp e B) (substTy (snoc tvar B) A)
  | .tmCAbs _ _ _ Γ k r A B e T =>
    [has (Env.co Γ ⟨k,r,A,B⟩) e T] ─── has Γ (cabs k r A B e) (bin implies (propTy k r A B) T)
  | .tmCApp _ _ _ Γ e g T k r A B =>
    [has Γ e (bin implies (propTy k r A B) T), coEq Γ g r A B] ─── has Γ (capp e g) T
  | .tmData _ _ _ _ s _ _ _ Γ i _ => [valid Γ] ─── has Γ (dataCon i) (renameTy Fin.elim0 s.ty)
  | .tmCase _ _ _ z _ Γ ks b c d ds ts rhs A e a _ =>
    IC.inferEach ((IC.positions [has Γ e (tyApps (dataTy a) ts), kind Γ A star]).append
      ⟨Fin z, fun i => has (branchEnv Γ (ds i) ts) (rhs i) (renameTy (Fin.castAdd (b i)) A)⟩)
      (has Γ (cases ks b c d A e rhs) A)
  | .tmCast _ _ _ Γ e g B A => [has Γ e A, coEq Γ g R A B] ─── has Γ (castTm e g) B
  | .tmContra _ _ _ Γ g A h j _ =>
    [coEq Env.empty g N (constant h) (constant j), kind Γ A star] ───
      has Γ (contra (renameCo Fin.elim0 Fin.elim0 g) A) A

end Languages.SystemFC
