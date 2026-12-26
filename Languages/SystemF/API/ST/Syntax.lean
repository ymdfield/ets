import Languages.SystemF.System

/-! Public operation types follow Moggi & Sabry (JFP 2001), §6.2, and GHC 9.8.4's
`Control.Monad.ST`, `Data.STRef` and `GHC.STRef`. Writes return `()`. Treat `Eq` as a
comparison function with its dictionary expanded. -/
namespace Languages.SystemF.ST
open ETS ETS.Binding

inductive Prim where
  | unitVal | boolVal (b : Bool) | caseUnit | caseBool
  | pure | bind | runST
  | newSTRef | readSTRef | writeSTRef | modifySTRef | modifySTRef' | eqSTRef

inductive Op : TwoLevel.Cat → Type where
  | unitTy : Op .ty
  | boolTy : Op .ty
  | st : Op .ty
  | stref : Op .ty
  | op (p : Prim) : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .st | .stref => ⟨Bool, fun _ => .type (fun _ => 0)⟩
    | .unitTy | .boolTy | .op _ => ⟨Empty, Empty.elim⟩

variable {E : Syntax} {n m : Nat}

variable [path : Signature.Path ops E]
def unitTy : Ty E n := path.right.node .unitTy ⟪⟫
def boolTy : Ty E n := path.right.node .boolTy ⟪⟫
def st (s A : Ty E n) : Ty E n := path.right.node .st ⟪s,A⟫
def stref (s A : Ty E n) : Ty E n := path.right.node .stref ⟪s,A⟫
def op (p : Prim) : Tm E n m := path.right.node (.op p) ⟪⟫
def unitVal : Tm E n m := op .unitVal
def boolVal (b : Bool) : Tm E n m := op (.boolVal b)
def caseUnit (A : Ty E n) (e x : Tm E n m) := app (app (tapp (op .caseUnit) A) e) x
def caseBool (A : Ty E n) (e x y : Tm E n m) := app (app (app (tapp (op .caseBool) A) e) x) y

local infixr:70 " ⇒ₜ " => arr

/-- Number variables from the outside in. `newSTRef` follows GHC's type argument order `∀a s`. In
`runST` the state variable is quantified inside the argument. -/
def scheme : Prim → Ty E 0
  | .unitVal => unitTy
  | .boolVal _ => boolTy
  | .caseUnit => all (unitTy ⇒ₜ tvar 0 ⇒ₜ tvar 0)
  | .caseBool => all (boolTy ⇒ₜ tvar 0 ⇒ₜ tvar 0 ⇒ₜ tvar 0)
  | .pure => all (all (tvar 1 ⇒ₜ st (tvar 0) (tvar 1)))
  | .bind => all (all (all (st (tvar 0) (tvar 1) ⇒ₜ
      (tvar 1 ⇒ₜ st (tvar 0) (tvar 2)) ⇒ₜ st (tvar 0) (tvar 2))))
  | .runST => all (all (st (tvar 1) (tvar 0)) ⇒ₜ tvar 0)
  | .newSTRef => all (all (tvar 0 ⇒ₜ st (tvar 1) (stref (tvar 1) (tvar 0))))
  | .readSTRef => all (all (stref (tvar 0) (tvar 1) ⇒ₜ st (tvar 0) (tvar 1)))
  | .writeSTRef => all (all (stref (tvar 0) (tvar 1) ⇒ₜ tvar 1 ⇒ₜ st (tvar 0) unitTy))
  | .modifySTRef | .modifySTRef' =>
    all (all (stref (tvar 0) (tvar 1) ⇒ₜ (tvar 1 ⇒ₜ tvar 1) ⇒ₜ st (tvar 0) unitTy))
  | .eqSTRef =>
    all (all (stref (tvar 0) (tvar 1) ⇒ₜ stref (tvar 0) (tvar 1) ⇒ₜ boolTy))

def op2 (p : Prim) (s A : Ty E n) : Tm E n m := tapp (tapp (op p) s) A
def ret (s A : Ty E n) (x : Tm E n m) := app (op2 .pure s A) x
def bindM (s A B : Ty E n) (x f : Tm E n m) := app (app (tapp (op2 .bind s A) B) x) f
def runST (A : Ty E n) (p : Tm E n m) := app (tapp (op .runST) A) p
def newSTRef (s A : Ty E n) (x : Tm E n m) := app (op2 .newSTRef A s) x
def readSTRef (s A : Ty E n) (r : Tm E n m) := app (op2 .readSTRef s A) r
def writeSTRef (s A : Ty E n) (r x : Tm E n m) := app (app (op2 .writeSTRef s A) r) x
def modifySTRef (s A : Ty E n) (r f : Tm E n m) := app (app (op2 .modifySTRef s A) r) f
def modifySTRef' (s A : Ty E n) (r f : Tm E n m) := app (app (op2 .modifySTRef' s A) r) f
def eqSTRef (s A : Ty E n) (r t : Tm E n m) := app (app (op2 .eqSTRef s A) r) t
def neSTRef (s A : Ty E n) (r t : Tm E n m) :=
  caseBool boolTy (eqSTRef s A r t) (boolVal false) (boolVal true)

namespace Runtime
/-- Represent the region and location declarations of Figure 7 by type and term binders. Each
location belongs to a region in this scope. Choose content types inside the binders. -/
structure Scope where
  regions : Nat
  name : Fin regions → Nat
  cells : Nat
  address : Fin cells → Fin regions × Nat

/-- Only the leading region and first `k` locations belong to the active store. The rest declare
references received from completed computations. -/
def Scope.active (D : Scope) (r k : Nat) : Scope where
  regions := D.regions + 1
  name := Fin.cases r D.name
  cells := k + D.cells
  address := Fin.addCases (fun i => (0,i.val))
    (fun i => ((D.address i).1.succ,(D.address i).2))

inductive Op : TwoLevel.Cat → Type where
  | run (r k : Nat) (D : Scope) : Op .tm
  | hide (D : Scope) : Op .tm
  | getST : Op .tm
  | setST : Op .tm
  | seq : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .run r k D =>
      let L := D.active r k
      ⟨Option (Fin k), fun _ => .term (fun _ => L.regions) L.cells⟩
    | .hide D => ⟨Unit, fun _ => .term (fun _ => D.regions) D.cells⟩
    | .getST | .setST => ⟨Empty, Empty.elim⟩
    | .seq => ⟨Bool, fun _ => .term (fun _ => 0) 0⟩

variable [rt : Signature.Path ops E]
def getST : Tm E n m := rt.right.node .getST ⟪⟫
/-- In Moggi & Sabry §6.2, `setST` returns the reference written to. -/
def setST : Tm E n m := rt.right.node .setST ⟪⟫
def setScheme [Signature.Path ST.ops E] : Ty E 0 :=
  let ref := stref (E := E) (n := 2) (tvar 0) (tvar 1)
  all (all (ref ⇒ₜ tvar 1 ⇒ₜ st (tvar 0) ref))

abbrev Body (E : Syntax) (n m : Nat) (D : Scope) := Tm E (n+D.regions) (m+D.cells)
def run (r k : Nat) (D : Scope) (h : Fin k → Body E n m (D.active r k))
    (e : Body E n m (D.active r k)) : Tm E n m :=
  rt.right.node (.run r k D) fun | none => e | some i => h i
def hide (D : Scope) (e : Body E n m D) : Tm E n m :=
  rt.right.node (.hide D) ⟪e⟫
def seq (x y : Tm E n m) : Tm E n m := rt.right.node .seq ⟪x,y⟫
end Runtime
end Languages.SystemF.ST
