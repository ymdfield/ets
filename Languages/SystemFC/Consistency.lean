import Languages.SystemFC.System

/-! Appendices A.1 and F.2. Value types, consistency and parallel rewriting in the base language. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role

/-- A.1: newtypes, variables and type families are not value heads. -/
inductive ValueType : Ty baseSyntax n → Prop where
  | data : ValueType (constant (dataTy i))
  | fn : ValueType (constant arrow)
  | propArrow : ValueType (constant implies)
  | eq : ValueType (constant (equality k r))
  | poly : ValueType (all k t)
  | app : ValueType t → ValueType (tyapp t s)

/-- F.2, definition 35. Only the heads are compared, not the arguments. -/
def TypeConsistent (t s : Ty baseSyntax n) : Prop :=
  ValueType t → ValueType s →
    (∀ h p (xs : Fin p → Ty baseSyntax n), t = tyApps h xs →
      ∃ (q : Nat) (ys : Fin q → Ty baseSyntax n), s = tyApps h ys) ∧
    (∀ k a, t = all k a → ∃ b, s = all k b)

/-- F.2, definition 36. Local term and equality assumptions are excluded. -/
def ContextConsistent (g : Parameter baseSyntax) : Prop :=
  ∀ n (ks : Fin n → Kind) γ t s,
    Base.Holds g (.coEq (typeContext ks) γ R t s) → TypeConsistent t s

variable {E : Syntax} [Decl E E]

/-- F.2: one parallel type rewrite, independent of term evaluation. -/
inductive TypeRed (g : Parameter E) :
    ∀ {n}, Ty E n → Role → Ty E n → Prop where
  | refl : TypeRed g t r t
  | app : TypeRed g a r b → TypeRed g x N y → TypeRed g (tyapp a x) r (tyapp b y)
  | tyCon {xs ys : Fin p → Ty E n} {rs : Fin p → Role} :
      rolesAt g h rs → (∀ i, TypeRed g (xs i) (rs i) (ys i)) →
      TypeRed g (tyApps h xs) R (tyApps h ys)
  | forallTy : TypeRed g a r b → TypeRed g (all k a) r (all k b)
  | tyFam {xs ys : Fin p → Ty E n} {f : Symbol (.family p)} :
      (∀ i, TypeRed g (xs i) N (ys i)) → TypeRed g (family f xs) r (family f ys)
  | ax {a : Symbol (.axiomName p)} {q : Eqn E p} (σ : Fin p → Ty E n) :
      g.axioms a = some (ks,q) → q.r.Subrole r →
      TypeRed g (substTy σ q.lhs) r (substTy σ q.rhs)
  | phantom : TypeRed g t P s

/-- F.2: zero or more parallel reductions at a fixed role. -/
def TypeRedSteps (g : Parameter E) (t : Ty E n) (r : Role) (s : Ty E n) : Prop :=
  t = s ∨ Relation.TransGen (fun a b => TypeRed g a r b) t s

/-- F.2, `τ₁ ⇔ρ τ₂`: both reductions end at the same type. -/
def TypeJoin (g : Parameter E) (t : Ty E n) (r : Role) (s : Ty E n) : Prop :=
  ∃ u, TypeRedSteps g t r u ∧ TypeRedSteps g s r u

end Languages.SystemFC
