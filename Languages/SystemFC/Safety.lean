import Languages.SystemFC.Safety.Progress

/-! JFP 2016 Theorems 34 and 51 and their consequence, soundness of finite executions. `Base` has
no extensions. Preservation requires `WellFormed`; progress and soundness additionally require
`GoodAxioms`. -/
namespace Languages.SystemFC.Base
open ETS

/-- Theorem 34. Close preservation for the ten root reduction rules under all frames. -/
theorem preservation : preservationGoal := by
  intro g wf
  apply preservationOfRoots
  intro i e e' root
  cases root <;> intro T h
  case sBeta => exact betaPreserves (g := g) h
  case sTBeta => exact tBetaPreserves (g := g) h
  case sCBeta => exact cBetaPreserves (g := g) h
  case sIota => exact iotaPreserves (g := g) h
  case sTrans => exact transPreserves (D₀ := (Base g).staticRules) h
  case sPush => rename_i cond; exact pushPreserves cond.2 h
  case sTPush => rename_i cond; exact tPushPreserves cond.2.1 cond.2.2 h
  case sCPush => rename_i cond; exact cPushPreserves wf cond.2.1 cond.2.2 h
  case sAPush => exact aPushPreserves wf h
  case sKPush => rename_i cond; exact kPushPreserves wf cond.1 cond.2 h

/-- Theorem 51. Allow arbitrary sequences of type variables. -/
theorem progressTypes : progressInTypeContexts :=
  fun _ wf good _ ks => progressEval wf good (typeContext ks)

/-- Observe empty-context evaluation at the initial judgment `top`. -/
theorem progress : progressGoal := by
  intro g wf good e A h
  rcases progressTypes g wf good 0 Fin.elim0 e A h with done | ⟨_,step⟩
  · exact .inl (.apply (.inl ⟨.finished e,⟨rfl⟩⟩) (Fin.cases done (fun i => nomatch i)))
  · exact .inr ⟨_,Dynamics.Step.under (D := (Base g).dyn) (i := Mode.eval _ _ _ Env.empty)
      (j := Mode.top) (.inl .observe) step⟩

/-- A term reached by finitely many reductions from the initial judgment retains its original type
and is final or can step. -/
theorem soundness : soundnessGoal :=
  Guarantees.soundnessOf Base PreservationReq ProgressReq progress preservation

end Languages.SystemFC.Base
