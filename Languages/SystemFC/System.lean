import Languages.SystemFC.Axioms
import Languages.SystemFC.Dynamics

/-! 基盤の規則を左側に固定する。`Holds` は合成した言語の静的導出である。
型保存は全判断、ETS の進行性と健全性は `top` を対象とする。 -/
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

/-- 定理51は任意個の型変数を許す。項変数と等式の仮定は含めない。 -/
def progressInTypeContexts : Prop :=
  ∀ g, PreservationReq g → ProgressReq g → ∀ n (ks : Fin n → Kind),
    ProgressAt (Base g) (.eval n 0 0 (typeContext ks))
end Base

end Languages.SystemFC
