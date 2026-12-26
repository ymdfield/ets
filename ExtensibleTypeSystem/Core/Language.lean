import ExtensibleTypeSystem.Core.ReductionSemantics

namespace ETS

/-- 基盤言語が拡張を適用して構成する値。`Spec i` は一歩の前後で固定する情報。 -/
structure Language where
  Judgment : Type
  staticRules : IC Judgment
  dyn : Dynamics
  Spec : dyn.Mode → Type
  typingJudgment : ∀ i, dyn.Config i → Spec i → Judgment
  start : dyn.Mode

def OK (L : Language) (i : L.dyn.Mode) (c : L.dyn.Config i) (a : L.Spec i) : Prop :=
  Derives L.staticRules (L.typingJudgment i c a)

end ETS
