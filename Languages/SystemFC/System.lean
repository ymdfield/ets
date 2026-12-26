import Languages.SystemFC.Axioms
import Languages.SystemFC.Dynamics

/-! Fix base rules on the left. `Holds` denotes static derivations of the composed language.
Preservation covers all judgments; ETS progress and soundness concern `top`. -/
namespace Languages.SystemFC
open ETS ETS.Binding

def assemble {E : Syntax} [Decl E E] (g : Parameter E) (extra : Component E) : Language :=
  (host g ⊕ₗ extra).language (T := Spec E) .top (typingJudgment E)

abbrev baseSyntax : Syntax := .empty V.scopes

def Base (g : Parameter baseSyntax) : Language := assemble g .empty
abbrev Base.Holds (g : Parameter baseSyntax) := Derives (Base g).staticRules
def Base.PreservationReq (g : Parameter baseSyntax) := WellFormed g (Base.Holds g)
def Base.ProgressReq (g : Parameter baseSyntax) := GoodAxioms g

namespace Base
def progressGoal := Guarantees.progressGoal Base PreservationReq ProgressReq
def preservationGoal := Guarantees.preservationGoal Base PreservationReq
def soundnessGoal := Guarantees.soundnessGoal Base PreservationReq ProgressReq

/-- Theorem 51 permits any number of type variables but no term variables or equality assumptions. -/
def progressInTypeContexts : Prop :=
  ∀ g, PreservationReq g → ProgressReq g → ∀ n (ks : Fin n → Kind),
    ProgressAt (Base g) (.eval n 0 0 (typeContext ks))
end Base

end Languages.SystemFC
