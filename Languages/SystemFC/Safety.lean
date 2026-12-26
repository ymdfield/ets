import Languages.SystemFC.Safety.Progress

/-! JFP 2016 の定理34・51と、両定理から従う有限実行の健全性。
`Base` は拡張を含まない。型保存の前提は `WellFormed`、進行性と健全性は
これに加えて `GoodAxioms` を要求する。 -/
namespace Languages.SystemFC.Base
open ETS

/-- 定理34。根簡約10規則の型保存を全フレームで閉じる。 -/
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

/-- 定理51。任意の型変数列を許す。 -/
theorem progressTypes : progressInTypeContexts :=
  fun _ wf good _ ks => progressEval wf good (typeContext ks)

/-- 空文脈の評価を開始判断 `top` で観測する。 -/
theorem progress : progressGoal := by
  intro g wf good e A h
  rcases progressTypes g wf good 0 Fin.elim0 e A h with done | ⟨_,step⟩
  · exact .inl (.apply (.inl ⟨.finished e,⟨rfl⟩⟩) (Fin.cases done (fun i => nomatch i)))
  · exact .inr ⟨_,Dynamics.Step.under (D := (Base g).dyn) (i := Mode.eval _ _ _ Env.empty)
      (j := Mode.top) (.inl .observe) step⟩

/-- 開始判断から有限回の簡約で到達した項は、元の型を持ち、終了形か一歩進める。 -/
theorem soundness : soundnessGoal :=
  Guarantees.soundnessOf Base PreservationReq ProgressReq progress preservation

end Languages.SystemFC.Base
