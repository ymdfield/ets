import Languages.SystemFC.System
import Languages.SystemFC.Prelude

/-! `ST` and `STRef` use nominal roles for state and representational roles for contents. Syntax
distinguishes public operations from regions, locations and local stores introduced only
during evaluation. -/
namespace Languages.SystemFC.ST
open ETS ETS.Binding Kind Role Cat

inductive Prim where
  | pure | bind | runST
  | newSTRef | readSTRef | writeSTRef | modifySTRef | modifySTRef' | eqSTRef

inductive Op : Cat → Type where
  | st : Op head
  | stref : Op head
  | op (p : Prim) : Op tm
  | machine (r size : Nat) : Op subject
  | storeSig (r size : Nat) : Op localDecl

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .st | .stref | .op _ => ⟨Empty, Empty.elim⟩
    | .machine _ l => ⟨Fin l ⊕ Fin l ⊕ Unit,
        Sum.elim (fun _ => slot ty 0 0 0) (fun _ => slot tm 0 0 0)⟩
    | .storeSig _ l => ⟨Fin l, fun _ => slot ty 0 0 0⟩

instance {E : Syntax} : Decl ops E where
  newtypeHeads := [.st]
  get
    | .st, _ | .stref, _ => (.arr star (.arr star star),[N,R])

variable {E : Syntax} {n u m : Nat} [path : Signature.Path ops E]

def stHead : TyConst E := path.right.node .st ⟪⟫
def refHead : TyConst E := path.right.node .stref ⟪⟫
def st (s A : Ty E n) := bin stHead s A
def stref (s A : Ty E n) := bin refHead s A
def op (p : Prim) : Tm E n u m := path.right.node (.op p) ⟪⟫

local infixr:70 " ⇒ₜ " => fn

/-- Public types in GHC 9.8.4. `newSTRef` uses `∀a s`; other reference operations use `∀s a`.
Casts on type arguments of `ST` and `STRef` use the roles in `Decl`. -/
def scheme : Prim → Ty E 0
  | .pure => all star (all star (tvar 1 ⇒ₜ st (tvar 0) (tvar 1)))
  | .bind => all star (all star (all star (st (tvar 0) (tvar 1) ⇒ₜ
      (tvar 1 ⇒ₜ st (tvar 0) (tvar 2)) ⇒ₜ st (tvar 0) (tvar 2))))
  | .runST => all star (all star (st (tvar 1) (tvar 0)) ⇒ₜ tvar 0)
  | .newSTRef => all star (all star (tvar 0 ⇒ₜ st (tvar 1) (stref (tvar 1) (tvar 0))))
  | .readSTRef => all star (all star (stref (tvar 0) (tvar 1) ⇒ₜ st (tvar 0) (tvar 1)))
  | .writeSTRef => all star (all star (stref (tvar 0) (tvar 1) ⇒ₜ tvar 1 ⇒ₜ st (tvar 0) unitTy))
  | .modifySTRef | .modifySTRef' =>
    all star (all star (stref (tvar 0) (tvar 1) ⇒ₜ (tvar 1 ⇒ₜ tvar 1) ⇒ₜ st (tvar 0) unitTy))
  | .eqSTRef =>
    all star (all star (stref (tvar 0) (tvar 1) ⇒ₜ stref (tvar 0) (tvar 1) ⇒ₜ boolTy))

def op2 (p : Prim) (s A : Ty E n) : Tm E n u m := tapp (tapp (op p) s) A
def ret (s A : Ty E n) (x : Tm E n u m) := app (op2 .pure s A) x
def bindM (s A B : Ty E n) (x f : Tm E n u m) := app (app (tapp (op2 .bind s A) B) x) f
def runST (A : Ty E n) (p : Tm E n u m) := app (tapp (op .runST) A) p
def newSTRef (A s : Ty E n) (x : Tm E n u m) := app (op2 .newSTRef A s) x
def readSTRef (s A : Ty E n) (r : Tm E n u m) := app (op2 .readSTRef s A) r
def writeSTRef (s A : Ty E n) (r x : Tm E n u m) := app (app (op2 .writeSTRef s A) r) x
def modifySTRef (s A : Ty E n) (r f : Tm E n u m) := app (app (op2 .modifySTRef s A) r) f
def modifySTRef' (s A : Ty E n) (r f : Tm E n u m) := app (app (op2 .modifySTRef' s A) r) f
def eqSTRef (s A : Ty E n) (r t : Tm E n u m) := app (app (op2 .eqSTRef s A) r) t
def neSTRef (s A : Ty E n) (r t : Tm E n u m) :=
  caseBool boolTy (eqSTRef s A r t) (boolVal false) (boolVal true)

def machine (r l : Nat) (ts : Fin l → Ty E n) (xs : Fin l → Tm E n u m)
    (e : Tm E n u m) : Subject E n u m :=
  path.right.node (.machine r l) fun
    | .inl i => inScope (ts i)
    | .inr (.inl i) => inScope (xs i)
    | .inr (.inr _) => inScope e
def storeSig (r l : Nat) (ts : Fin l → Ty E n) : LocalDecl E n :=
  path.right.node (.storeSig r l) fun i => inScope (ts i)

namespace Runtime
/-- Among the dynamic type declarations of Figure 7, distinguish active regions from those whose
heaps have been discarded. IDs in `run` and store declarations refer only to active regions. -/
inductive Region where
  | live (r : Nat)
  | retired (r : Nat)
  deriving DecidableEq

inductive Op : Cat → Type where
  | region (r : Region) : Op ty
  | stateCo : Op co
  | resultCo : Op co
  | loc (r : Region) (i : Nat) : Op tm
  | getST : Op tm
  | setST : Op tm
  | run (r size : Nat) : Op tm
  | seq : Op tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .region _ => ⟨Empty, Empty.elim⟩
    | .stateCo | .resultCo => ⟨Unit, ⟪slot co 0 0 0⟫⟩
    | .loc .. => ⟨Unit, ⟪slot ty 0 0 0⟫⟩
    | .getST => ⟨Bool ⊕ Unit, Sum.elim (fun _ => slot ty 0 0 0) (fun _ => slot tm 0 0 0)⟩
    | .setST => ⟨Bool ⊕ Bool, Sum.elim (fun _ => slot ty 0 0 0) (fun _ => slot tm 0 0 0)⟩
    | .seq => ⟨Bool, ⟪slot tm 0 0 0,slot tm 0 0 0⟫⟩
    | .run _ l => ⟨Fin l ⊕ Fin l ⊕ Unit,
        Sum.elim (fun _ => slot ty 0 0 0) (fun _ => slot tm 0 0 0)⟩

instance : Decl ops E where
  get a := nomatch a

variable [rt : Signature.Path ops E]
/-- Projections obtained by internally expanding `ST` on both sides to
`State# s → (# State# s, a #)`. The `State#` argument yields nominal state equality; the returned tuple yields
representational result equality. -/
def stateCo (g : Co E n u) : Co E n u := rt.right.node .stateCo ⟪inScope g⟫
def resultCo (g : Co E n u) : Co E n u := rt.right.node .resultCo ⟪inScope g⟫
def seq (x y : Tm E n u m) : Tm E n u m := rt.right.node .seq ⟪inScope x,inScope y⟫
def region (r : Region) : Ty E n := rt.right.node (.region r) ⟪⟫
def loc (r : Region) (i : Nat) (A : Ty E n) : Tm E n u m := rt.right.node (.loc r i) ⟪inScope A⟫
/-- Saturated actions of Figure 7. Match locations when executing the action. -/
def getST (s A : Ty E n) (x : Tm E n u m) : Tm E n u m :=
  rt.right.node .getST fun
    | .inl true => inScope s
    | .inl false => inScope A
    | .inr _ => inScope x
def setST (s A : Ty E n) (x y : Tm E n u m) : Tm E n u m :=
  rt.right.node .setST fun
    | .inl true => inScope s
    | .inl false => inScope A
    | .inr true => inScope x
    | .inr false => inScope y
def run (r l : Nat) (ts : Fin l → Ty E n) (xs : Fin l → Tm E n u m)
    (e : Tm E n u m) : Tm E n u m :=
  rt.right.node (.run r l) fun
    | .inl i => inScope (ts i)
    | .inr (.inl i) => inScope (xs i)
    | .inr (.inr _) => inScope e

instance {P : Syntax} : Signature.Path ops (P ⊕ₛ ops) := .right .here

private def Region.close (r : Nat) : Region → Region
  | .live t => if t = r then .retired t else .live t
  | .retired t => .retired t

/-- Retain declarations needed after disposal for region names and locations remaining in the
result of `runST`. Locations carry content types. Apply the same replacement in type
arguments, equality evidence and under binders. -/
def retire {P : Syntax} (r : Nat) {i}
    (t : Tree (SystemFC.ops ⊕ₛ P ⊕ₛ ops).container i) :
    Tree (SystemFC.ops ⊕ₛ P ⊕ₛ ops).container i :=
  match i,t with
  | ⟨_,_⟩, .node (.inl v) cs => .node (.inl v) cs
  | ⟨_,_⟩, .node (.inr (.inl a)) cs => .node (.inr (.inl a)) fun j => retire r (cs j)
  | ⟨_,_⟩, .node (.inr (.inr (.inl a))) cs => .node (.inr (.inr (.inl a))) fun j => retire r (cs j)
  | ⟨ty,_⟩, .node (.inr (.inr (.inr (.region s)))) cs =>
      .node (.inr (.inr (.inr (.region (s.close r))))) cs
  | ⟨co,_⟩, .node (.inr (.inr (.inr .stateCo))) cs =>
      .node (.inr (.inr (.inr .stateCo))) fun j => retire r (cs j)
  | ⟨co,_⟩, .node (.inr (.inr (.inr .resultCo))) cs =>
      .node (.inr (.inr (.inr .resultCo))) fun j => retire r (cs j)
  | ⟨tm,_⟩, .node (.inr (.inr (.inr (.loc s a)))) cs =>
      .node (.inr (.inr (.inr (.loc (s.close r) a)))) fun j => retire r (cs j)
  | ⟨tm,_⟩, .node (.inr (.inr (.inr .getST))) cs =>
      .node (.inr (.inr (.inr .getST))) fun j => retire r (cs j)
  | ⟨tm,_⟩, .node (.inr (.inr (.inr .setST))) cs =>
      .node (.inr (.inr (.inr .setST))) fun j => retire r (cs j)
  | ⟨tm,_⟩, .node (.inr (.inr (.inr (.run s l)))) cs =>
      .node (.inr (.inr (.inr (.run s l)))) fun j => retire r (cs j)
  | ⟨tm,_⟩, .node (.inr (.inr (.inr .seq))) cs =>
      .node (.inr (.inr (.inr .seq))) fun j => retire r (cs j)
termination_by structural t
end Runtime

end Languages.SystemFC.ST
