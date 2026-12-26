import Languages.SystemFC.Static

/-! Appendices B and F.1. Well-formedness of the global environment and additional axiom
constraints for progress. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role

variable {E : Syntax}

/-- F.1(1): a newtype is defined at the head of the left side.
    Occurrences in other right sides are references, not definitions. -/
def DefinesNewtype (q : Eqn E p) (j : Symbol .newtype) : Prop :=
  q.lhs = tyApps (newTy j) (@tvar E p) ∧ q.r = R

def WellFormed [Decl E E] (g : Parameter E) (holds : Judgment E → Prop) : Prop :=
  (∀ p (a : Symbol (.axiomName p)) ks (q : Eqn E p), g.axioms a = some (ks,q) →
    let Γ := typeContext (E := E) ks
    holds (.kind Γ q.lhs q.k) ∧ holds (.kind Γ q.rhs q.k)) ∧
  (∀ i p b c d (s : KDecl E p b c d), g.constructors i = some ⟨p,b,c,d,s⟩ →
    holds (.kind Env.empty s.ty star) ∧
    ∃ k, ∃ rs : Fin p → Role, info g (dataTy s.parent) = some (k,List.ofFn rs) ∧
      let Ω := some ∘ joinVec rs (fun _ : Fin b => N)
      (∀ j, holds (.roleOf Ω (s.eqs j).ty R)) ∧ (∀ j, holds (.roleOf Ω (s.fields j) R))) ∧
  (∀ i k rs, g.nt i = some (k,rs) →
    ∃ (p : Nat) (a : Symbol (.axiomName p)) (ks : Fin p → Kind) (q : Eqn E p) (ρ : Fin p → Role),
      g.axioms a = some (ks,q) ∧ DefinesNewtype q i ∧ List.ofFn ρ = rs ∧ holds (.roleOf (some ∘ ρ) q.rhs R))

inductive Pattern : ∀ {n}, Ty E n → (Fin n → Nat) → Prop where
  | tv {n : Nat} (i : Fin n) : Pattern (tvar i) (fun j => if i = j then 1 else 0)
  | hd : Pattern (constant h) (fun _ => 0)
  | ap : Pattern a f → Pattern b g → Pattern (tyapp a b) (fun j => f j + g j)
  | bind : Pattern a f → Pattern (all k a) (fun j => f j.castSucc)

def GoodAxioms (g : Parameter E) : Prop :=
  (∀ p (i : Symbol (.axiomName p)) ks (q : Eqn E p), g.axioms i = some (ks,q) →
    (∃ j k rs, g.nt j = some (k,rs) ∧ DefinesNewtype q j ∧ rs.length = p ∧
      ∀ p' (i' : Symbol (.axiomName p')) ks' (q' : Eqn E p'), g.axioms i' = some (ks',q') →
        DefinesNewtype q' j → (⟨p,i⟩ : Σ n, Symbol (.axiomName n)) = ⟨p',i'⟩) ∨
    (∃ (n : Nat) (f : Symbol (.family n)) (ts : Fin n → Ty E p) (count : Fin n → Fin p → Nat),
      q.lhs = family f ts ∧ q.r = N ∧
      (∀ j, Pattern (ts j) (count j)) ∧
      ∀ x, (List.ofFn fun j => count j x).sum = 1)) ∧
  (∀ p p' (i : Symbol (.axiomName p)) (j : Symbol (.axiomName p')) ks ks' (q : Eqn E p) (q' : Eqn E p'),
    g.axioms i = some (ks,q) → g.axioms j = some (ks',q') →
    q.r = N → q'.r = N → ∀ n (a : Fin p → Ty E n) (b : Fin p' → Ty E n),
      substTy a q.lhs = substTy b q'.lhs → substTy a q.rhs = substTy b q'.rhs)

end Languages.SystemFC
