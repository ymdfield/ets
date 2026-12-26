import Languages.Counter.Examples

assert_not_imported ExtensibleTypeSystem.Commands

namespace Checks
open Languages Languages.Counter ETS

abbrev Combined := counter Pause

-- Even across imports, each dependency appears once, before its dependents.
example : Combined = counter [Reset.extension, Pause.extension] := rfl
example : WithPause = Combined := rfl
example : Combined.dyn.Step () 5 1 := resetUnder
example : ¬ Preservation Overflow := overflow

def Base : IC Nat := ⋃ᵢ n : Nat, [n] ─── n + 1
def Extension : IC Nat := [] ─── 0

-- Derive a premise of a base rule using an extension rule.
example : Derives (Base ⊕ᵢ Extension) 1 := by
  refine .apply (.inl ⟨0, ⟨rfl⟩⟩) ?_
  intro p
  obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact .apply (.inr ⟨rfl⟩) (fun i => Fin.elim0 i)

end Checks
