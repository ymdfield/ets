import ExtensibleTypeSystem.Core
import Lean.Elab.Print

/-! 言語の定義を展開し、指定された言語に対する定理の型と公理依存を照合する。 -/
namespace ETS.Commands
open Lean Elab Command

private def languageName (id : Ident) : CommandElabM Name := do
  let n ← resolveGlobalConstNoOverload id
  let info ← getConstInfo n
  let result := if info.type.isForall then info.type.bindingBody! else info.type
  unless !result.hasLooseBVars && (← liftTermElabM (Meta.isDefEq result (mkConst ``ETS.Language))) do
    throwErrorAt id "ETS.Language または引数を一つ取る言語族が必要です: {n}"
  return n

/-- 構造体の外側だけを展開し、規則や関数の名前を残す。 -/
private def printFields (typeName : Name) (obj : Expr) : MetaM Unit := do
  let fields := getStructureFields (← getEnv) typeName
  for field in fields, i in [:fields.size] do
    if typeName == ``Language && field == `dyn then continue
    let proj := Expr.proj typeName i obj
    let value := (← Meta.reduceProj? proj).getD proj
    logInfo m!"{typeName}.{field} := {value}"

elab "#print_language " id:ident : command => do
  let n ← languageName id
  elabCommand (← `(#print $id))
  let ty := (← getConstInfo n).type
  liftTermElabM <| Meta.forallTelescope ty fun xs _ => do
    let lang := mkAppN (mkConst n) xs
    printFields ``Language lang
    printFields ``Dynamics (mkApp (mkConst ``Language.dyn) lang)

/-- 定理の型を、言語とコアの命題から独立に再構成する。 -/
private def expectedGoal (l prop : Name) : MetaM Expr := do
  let ty := (← getConstInfo l).type
  if !ty.isForall then return mkApp (mkConst prop) (mkConst l)
  Meta.forallTelescope ty fun xs _ => do
    let req := fun key => do
      let p ← Meta.mkAppM (l ++ key) xs
      unless ← Meta.isProp p do throwError "{l ++ key} は命題を返す必要があります"
      return p
    let target := mkApp (mkConst prop) (mkAppN (mkConst l) xs)
    let body ← if prop == ``Preservation then pure target else mkArrow (← req `ProgressReq) target
    Meta.mkForallFVars xs (← mkArrow (← req `PreservationReq) body)

private def guarantees (id : Ident) (strict : Bool) : CommandElabM Unit := do
  let l ← languageName id
  for (key, prop) in [(`progress, ``Progress), (`preservation, ``Preservation),
      (`soundness, ``Soundness)] do
    let n := l ++ key
    let expected ← liftTermElabM (expectedGoal l prop)
    let some info := (← getEnv).find? n | do
      if strict then throwErrorAt id "証明がありません: {n} : {expected}"
      logInfo m!"証明なし: {n} : {expected}"
      continue
    unless info.isTheorem && (← liftTermElabM (Meta.isDefEq info.type expected)) do
      throwErrorAt id "{n} は {expected} の定理ではありません。実際の型: {info.type}"
    let axioms ← collectAxioms n
    if strict then
      let rejected := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
      unless rejected.isEmpty do throwErrorAt id "{n} の許可されていない公理依存: {rejected}"
    logInfo m!"{n} : {info.type}\n公理依存: {axioms}"

elab "#print_guarantees " id:ident : command => guarantees id false
elab "#check_language " id:ident : command => guarantees id true

end ETS.Commands
