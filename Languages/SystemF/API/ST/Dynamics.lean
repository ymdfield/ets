import Languages.SystemF.API.ST.Erasure

/-! Express successful evaluation in Moggi & Sabry (2001), §6.1, Figure 6, as small steps of
ordinary evaluation and ST execution. Each `run` holds a local store; only the region ID
supply threads through the entire evaluation. GHC.STRef functions match on `STRef` before
returning `ST`. In Figure 6, `getST` and `setST` construct actions without evaluating their
arguments. -/
namespace Languages.SystemF.ST.Erased
open ETS ETS.Binding

abbrev Expr := Term 0
abbrev State := Nat × Expr
local notation "ap" => Untyped.app

inductive Mode where
  | start
  | eval
  | exec (r : Nat)

abbrev Config : Mode → Type
  | .start => Closed WithST.source ⊕ State
  | .eval => State
  | .exec _ => Nat × Heap 0 × Expr

def caseUnit (e x : Expr) := ap (ap (op .caseUnit) e) x
def caseBool (e x y : Expr) := ap (ap (ap (op .caseBool) e) x) y
def ret (x : Expr) := ap (op .pure) x
def bindM (x f : Expr) := ap (ap (op .bind) x) f
def newSTRef (x : Expr) := ap (op .newSTRef) x
def readSTRef (ref : Expr) := ap (op .readSTRef) ref
def writeSTRef (ref x : Expr) := ap (ap (op .writeSTRef) ref) x
def getRef (ref : Expr) := ap getST ref
def setRef (ref x : Expr) := ap (ap setST ref) x
def eqSTRef (x y : Expr) := ap (ap (op .eqSTRef) x) y

inductive Value : Expr → Prop where
  | prim (p) : Value (op p)
  | partialUnit (e) : Value (ap (op .caseUnit) e)
  | partialBool (e) : Value (ap (op .caseBool) e)
  | partialBoolThen (e x) : Value (ap (ap (op .caseBool) e) x)
  | partialBind (x) : Value (ap (op .bind) x)
  | partialWrite (x) : Value (ap (op .writeSTRef) x)
  | partialModify (x) : Value (ap (op .modifySTRef) x)
  | partialModify' (x) : Value (ap (op .modifySTRef') x)
  | partialEq (x) : Value (ap (op .eqSTRef) x)
  | pureV (x) : Value (ret x)
  | bindV (x f) : Value (bindM x f)
  | newV (x) : Value (newSTRef x)
  | get : Value getST
  | getV (x) : Value (getRef x)
  | set : Value setST
  | partialSet (x) : Value (ap setST x)
  | setV (x y) : Value (setRef x y)
  | location (r i) : Value (loc r i)

def finalRules : IC (Sigma Config) :=
  (⋃ᵢ z : State, [⟨.eval,z⟩] ─── ⟨.start,.inr z⟩) ⊕ᵢ
  IC.facts fun
    | ⟨.start,_⟩ => False
    | ⟨.eval,_,e⟩ => Value e
    | ⟨.exec _,_,_,e⟩ => ∃ x, e = ret x

inductive Frame : Mode → Mode → Type where
  | executing : Frame .eval .start
  | unitScrutinee (x : Expr) : Frame .eval .eval
  | boolScrutinee (x y : Expr) : Frame .eval .eval
  | underRun (r) : Frame (.exec r) .eval
  | ordinary (r) (h : Heap 0) : Frame .eval (.exec r)
  | underBind (r) (f : Expr) : Frame (.exec r) (.exec r)
  | matchRead : Frame .eval .eval
  | matchWrite (x : Expr) : Frame .eval .eval
  | forceGet (r) (h : Heap 0) : Frame .eval (.exec r)
  | forceSet (r) (h : Heap 0) (x : Expr) : Frame .eval (.exec r)
  | eqLeft (y : Expr) : Frame .eval .eval
  | eqRight (r i : Nat) : Frame .eval .eval
  | seqFirst (y : Expr) : Frame .eval .eval

def fill : ∀ {i j}, Frame i j → Config i → Config j
  | _, _, .executing, z => .inr z
  | _, _, .unitScrutinee x, (n,e) => (n,caseUnit e x)
  | _, _, .boolScrutinee x y, (n,e) => (n,caseBool e x y)
  | _, _, .underRun r, (n,h,e) => (n,run r h e)
  | _, _, .ordinary _ h, (n,e) => (n,h,e)
  | _, _, .underBind _ f, (n,h,e) => (n,h,bindM e f)
  | _, _, .matchRead, (n,e) => (n,readSTRef e)
  | _, _, .matchWrite x, (n,e) => (n,writeSTRef e x)
  | _, _, .forceGet _ h, (n,e) => (n,h,getRef e)
  | _, _, .forceSet _ h x, (n,e) => (n,h,setRef e x)
  | _, _, .eqLeft y, (n,e) => (n,eqSTRef e y)
  | _, _, .eqRight r i, (n,e) => (n,eqSTRef (loc r i) e)
  | _, _, .seqFirst y, (n,e) => (n,seq e y)

/-- Expanding the let by name in Data.STRef's `let x' = f x in x' seq writeSTRef ref x'` produces
two occurrences of `f x`. -/
def update (beforeWrite : Term 1 → Term 1 → Term 1) (ref f : Expr) : Expr :=
  let x := ap (Untyped.subst Fin.elim0 f) (Untyped.var 0)
  let write := ap (ap (op .writeSTRef) (Untyped.subst Fin.elim0 ref)) x
  bindM (readSTRef ref) (Untyped.lam (beforeWrite x write))

inductive Root (Final : ∀ i, Config i → Prop) : ∀ i, Config i → Config i → Prop where
  | eraseTypes (e) : Root Final .start (.inl e) (.inr (0, compile e))
  | unitCase (n x) : Root Final .eval (n,caseUnit (op .unitVal) x) (n,x)
  | boolCase (n b x y) : Root Final .eval (n,caseBool (op (.boolVal b)) x y) (n,if b then x else y)
  | enter (n p) :
    Root Final .eval (n,ap (op .runST) p) (n+1,run n ⟨0,Fin.elim0⟩ p)
  | exit (n r h x) : Root Final .eval (n,run r h (ret x)) (n,x)
  | bindPure (n r h x f) :
    Root Final (.exec r) (n,h,bindM (ret x) f) (n,h,ap f x)
  | newRef (n r) (h : Heap 0) (x) :
    Root Final (.exec r) (n,h,newSTRef x) (n,⟨h.1+1,snoc h.2 x⟩,ret (loc r h.1))
  | read (n r i) :
    Root Final .eval (n,readSTRef (loc r i)) (n,getRef (loc r i))
  | write (n r i x) :
    Root Final .eval (n,writeSTRef (loc r i) x)
      (n,bindM (setRef (loc r i) x) (Untyped.lam (ap (op .pure) (op .unitVal))))
  /-- The location in Figure 6 is address `i`. The region ID `t` is for comparison, not store
  selection. -/
  | get (n r) (h : Heap 0) (i : Fin h.1) (t) :
    Root Final (.exec r) (n,h,getRef (loc t i)) (n,h,ret (h.2 i))
  | set (n r) (h : Heap 0) (i : Fin h.1) (t x) :
    Root Final (.exec r) (n,h,setRef (loc t i) x)
      (n,⟨h.1,fun j => if j = i then x else h.2 j⟩,ret (loc t i))
  | modify (n ref f) :
    Root Final .eval (n,ap (ap (op .modifySTRef) ref) f) (n,update (fun _ y => y) ref f)
  | modify' (n ref f) :
    Root Final .eval (n,ap (ap (op .modifySTRef') ref) f) (n,update seq ref f)
  | force (n x y) : Final .eval (n,x) →
    Root Final .eval (n,seq x y) (n,y)
  | compare (n r i t j) :
    Root Final .eval (n,eqSTRef (loc r i) (loc t j)) (n,op (.boolVal (r == t && i == j)))

end Languages.SystemF.ST.Erased
