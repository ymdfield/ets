import ExtensibleTypeSystem.Core
import Lean.Elab.Print

/-! Unfold language definitions and check theorem types and axiom dependencies for the specified
language. -/
namespace ETS.Commands
open Lean Elab Command

private def languageName (id : Ident) : CommandElabM Name := do
  let n ← resolveGlobalConstNoOverload id
  let info ← getConstInfo n
  let result := if info.type.isForall then info.type.bindingBody! else info.type
  unless !result.hasLooseBVars && (← liftTermElabM (Meta.isDefEq result (mkConst ``ETS.Language))) do
    throwErrorAt id "Expected an ETS.Language or a language family taking one argument: {n}"
  return n

/-- Unfold only the outer structure, retaining rule and function names. -/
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

/-- Independently reconstruct the theorem type from the language and the core proposition. -/
private def expectedGoal (l prop : Name) : MetaM Expr := do
  let ty := (← getConstInfo l).type
  if !ty.isForall then return mkApp (mkConst prop) (mkConst l)
  Meta.forallTelescope ty fun xs _ => do
    let req := fun key => do
      let p ← Meta.mkAppM (l ++ key) xs
      unless ← Meta.isProp p do throwError "{l ++ key} must return a proposition"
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
      if strict then throwErrorAt id "Missing proof: {n} : {expected}"
      logInfo m!"No proof: {n} : {expected}"
      continue
    unless info.isTheorem && (← liftTermElabM (Meta.isDefEq info.type expected)) do
      throwErrorAt id "{n} is not a theorem of type {expected}. Actual type: {info.type}"
    let axioms ← collectAxioms n
    if strict then
      let rejected := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
      unless rejected.isEmpty do throwErrorAt id "Disallowed axiom dependencies of {n}: {rejected}"
    logInfo m!"{n} : {info.type}\nAxiom dependencies: {axioms}"

elab "#print_guarantees " id:ident : command => guarantees id false
elab "#check_language " id:ident : command => guarantees id true

end ETS.Commands
