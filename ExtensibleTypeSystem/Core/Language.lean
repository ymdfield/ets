import ExtensibleTypeSystem.Core.ReductionSemantics

namespace ETS

/-- The value the base language constructs by applying an extension. `Spec i` specifies what stays
fixed across a step. -/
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
