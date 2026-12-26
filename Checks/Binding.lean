import ExtensibleTypeSystem

assert_not_imported ExtensibleTypeSystem.Commands Languages

namespace Checks.Binding
open ETS ETS.Binding

private def lambda : IC Unit where
  Shape _ := Unit
  Pos _ := Unit
  next _ _ := ()

private def bindOne : Binders lambda := fun _ _ _ => 1
private abbrev scope (n : Nat) : Unit → Nat := fun _ => n
private def absTerm {n} (t : Term bindOne () (scope (n+1))) : Term bindOne () (scope n) :=
  node bindOne () (fun _ => t)
private def v {n} (i : Fin n) : Term bindOne () (scope n) := var bindOne i
private def replaceOne : Sub bindOne (scope 1) (scope 2) :=
  fun _ _ => var bindOne ⟨1, Nat.lt_succ_self 1⟩

-- The image of a free variable differs from the new position of a bound variable.
example : subst bindOne replaceOne (absTerm (v (n := 2) 0)) = absTerm (v (n := 3) 1) := rfl
example : subst bindOne replaceOne (absTerm (v (n := 2) 1)) = absTerm (v (n := 3) 2) := rfl

end Checks.Binding
