import Languages.SystemFC.Static

/-! Ordered lifting from Appendix E.1 and S_KPush from Appendix A.3. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role

variable {E : Syntax} [Decl E E]

def tyConstPrefix (env : Parameter E) {p} (t : Ty E p) : Prop :=
  ∃ l h, ∃ (ts : Fin l → Ty E p) (rs : Fin l → Role), t = tyApps h ts ∧ rolesAt env h rs

/-- E.1: only variables in the substitution domain contribute coercion judgments.
    The two substitutions agree on all other variables. -/
def liftEndpoints (holds : Judgment E → Prop) (Γ : Env E n u m)
    (σ : Fin p → Fin n ⊕ Co E n u) (xs ys : Fin p → Ty E n) : Prop :=
  ∀ i, match σ i with
    | .inl j => xs i = tvar j ∧ ys i = tvar j
    | .inr g => ∃ r, holds (.coEq Γ g r (xs i) (ys i))

def skipPhantom (holds : Judgment E → Prop) (Γ : Env E n u m)
    (σ : Fin p → Fin n ⊕ Co E n u) (r : Role) : Prop :=
  r = P → ¬ ∃ xs ys, liftEndpoints holds Γ σ xs ys

/-- Ordered graph of E.1. A mapped variable uses `sub` at R precisely when
    the same-role clause cannot type its evidence at R in the current context. -/
inductive Lift (env : Parameter E)
    (holds : Judgment E → Prop) :
    ∀ {n u m p}, Env E n u m → (Fin p → Fin n ⊕ Co E n u) → Ty E p → Role → Co E n u → Prop where
  | ph : liftEndpoints holds Γ σ xs ys →
      Lift env holds Γ σ t P (phantom (substTy xs t) (substTy ys t))
  | variableAt {σ : Fin p → Fin n ⊕ Co E n u} (i : Fin p) :
      skipPhantom holds Γ σ r → σ i = .inr g → holds (.coEq Γ g r a b) →
      Lift env holds Γ σ (tvar i) r g
  | subVar {σ : Fin p → Fin n ⊕ Co E n u} (i : Fin p) :
      σ i = .inr g → (¬ ∃ a b, holds (.coEq Γ g R a b)) →
      Lift env holds Γ σ (tvar i) R (sub g)
  | unmappedN {σ : Fin p → Fin n ⊕ Co E n u} (i : Fin p) :
      σ i = .inl j → Lift env holds Γ σ (tvar i) N (refl (tvar j))
  | unmappedR {σ : Fin p → Fin n ⊕ Co E n u} (i : Fin p) :
      σ i = .inl j → Lift env holds Γ σ (tvar i) R (sub (refl (tvar j)))
  | tyConst :
      Lift env holds Γ σ (constant h) N (refl (constant h))
  | tyConstApp {ts : Fin l → Ty E p} {rs : Fin l → Role} {cs : Fin l → Co E n u} :
      rolesAt env h rs → (∀ i, Lift env holds Γ σ (ts i) (rs i) (cs i)) →
      Lift env holds Γ σ (tyApps h ts) R (tyConCo l h cs)
  | ap :
      skipPhantom holds Γ σ r → (r = R → ¬tyConstPrefix env (tyapp a b)) →
      Lift env holds Γ σ a r g → Lift env holds Γ σ b N h →
      Lift env holds Γ σ (tyapp a b) r (appCo g h)
  | forallTy {Γ : Env E n u m} {σ : Fin p → Fin n ⊕ Co E n u} :
      skipPhantom holds Γ σ r →
      Lift env holds (.ty Γ k)
        (snoc (fun i => Sum.map Fin.castSucc (renameCo Fin.castSucc id) (σ i)) (.inl (Fin.last n)))
        a r g →
      Lift env holds Γ σ (all k a) r (allCo k g)
  | fam {ts : Fin l → Ty E p} {cs : Fin l → Co E n u} :
      (∀ i, Lift env holds Γ σ (ts i) N (cs i)) →
      Lift env holds Γ σ (family f ts) N (familyCo f cs)
  | famR {ts : Fin l → Ty E p} {cs : Fin l → Co E n u} :
      (∀ i, Lift env holds Γ σ (ts i) N (cs i)) →
      Lift env holds Γ σ (family f ts) R (sub (familyCo f cs))

/-- A.3: an equality premise with an explicit kind constrains both endpoints. -/
def Eqn.Witness (q : Eqn E n) (holds : Judgment E → Prop) (Γ : Env E n u m) (g : Co E n u) : Prop :=
  holds (.coEq Γ g q.r q.lhs q.rhs) ∧ holds (.kind Γ q.lhs q.k) ∧ holds (.kind Γ q.rhs q.k)

def pushK (env : Parameter E)
    (holds : Judgment E → Prop) (Γ : Env E n u m)
    (s : KDecl E p b c d) (η : Co E n u) (as bs : Fin p → Ty E n) (ts : Fin b → Ty E n)
    (gs hs : Fin c → Co E n u) (xs ys : Fin d → Tm E n u m) : Prop :=
  let args := joinVec as ts
  let proofs := joinVec (fun i : Fin p => nth (i.val+1) η) (fun j => refl (ts j))
  let lift := Lift env holds Γ (Sum.inr ∘ proofs)
  holds (.coEq Γ η R (tyApps (dataTy s.parent) as) (tyApps (dataTy s.parent) bs)) ∧
  (∀ i, let q := s.eqs i
        (q.map (substTy args)).Witness holds Γ (gs i) ∧
        ∃ l r, lift q.lhs q.r l ∧ lift q.rhs q.r r ∧ hs i = trans (trans (sym l) (gs i)) r) ∧
  (∀ i, ∃ g, lift (s.fields i) R g ∧ ys i = castTm (xs i) g)

end Languages.SystemFC
