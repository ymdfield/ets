import Languages.SystemF.Erasure

/-! Call-by-name polymorphic fixed point. `fix @A f` unfolds once without first evaluating `f`. -/
namespace Languages.SystemF
open ETS ETS.Binding

namespace Fix
inductive Op : TwoLevel.Cat → Type where
  | fix : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .fix => ⟨Empty, Empty.elim⟩

variable {E : Syntax} [path : Signature.Path ops E]

def fix : Tm E n m := path.right.node .fix ⟪⟫
def scheme : Ty E n :=
  let A := tvar (E := E) (Fin.last n)
  all (arr (arr A A) A)

inductive Root : Closed E → Closed E → Prop where
  | unfoldFix (A : Ty E 0) (f : Closed E) :
    Root (app (tapp fix A) f) (app f (app (tapp fix A) f))

def component : Component E where
  rules := ⋃ᵢ n : Nat, ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E n m, [] ─── Judgment.has Γ fix scheme
  values _ := IC.facts fun x => x.2 = fix ∨ ∃ A, x.2 = tapp fix A
  Frame _ _ _ _ := Empty
  fill := fun _ _ {_ _} f => nomatch f
  root _ _ _ _ _ := Root

def erased : Untyped.Term E m := path.right.node .fix ⟪⟫

inductive ErasedRoot {S : Type} : S × Untyped.Term E 0 → S × Untyped.Term E 0 → Prop where
  | unfoldFix (s f) :
    ErasedRoot (s,Untyped.app erased f) (s,Untyped.app f (Untyped.app erased f))

def erasedComponent {S J : Type} : Untyped.Component E S J where
  rules := IC.empty _
  values _ := IC.facts fun x => x.2.2 = erased
  Frame _ _ _ _ := Empty
  fill := fun _ _ {_ _} f => nomatch f
  root _ _ _ _ _ := ErasedRoot
end Fix

instance : Signature.Path Fix.ops Fix.ops := .here
def WithFix := assemble Fix.ops Fix.component

end Languages.SystemF
