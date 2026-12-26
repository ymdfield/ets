import Languages.SystemF.API.ST.Dynamics

/-! Moggi & Sabry, §6.3, Figures 7 and 8. Derive successes and errors from terms before type
erasure. `L` supplies binding sites for locations and regions throughout the derivation.
`Layout.fresh` specifies name generation order and freshness. Type variables occur in order:
regions, locals inside `seq`, free variables, then variables opened during evaluation.
Allocations appear newest first, as in `Dynamics.traces`. -/
namespace Languages.SystemF.WithST
open ETS.Binding Languages.SystemF.ST ST.Runtime

inductive Address where
  | region (r : Nat)
  | cell (r i : Nat)

inductive Allocation (n : Nat) where
  | localType (i : Nat)
  | region (r : Nat)
  | cell (r i : Nat) (content : Ty WithST.ops n)

def Allocation.address {n} : Allocation n → Option Address
  | .localType _ => none
  | .region r => some (.region r)
  | .cell r i _ => some (.cell r i)

def Allocation.map {n k} (f : Ty WithST.ops n → Ty WithST.ops k) : Allocation n → Allocation k
  | .localType i => .localType i
  | .region r => .region r
  | .cell r i A => .cell r i (f A)

namespace Instrumented
abbrev Term (L : Scope) (n : Nat) := Tm WithST.ops (L.regions+n) L.cells
abbrev Heap (L : Scope) (n : Nat) := Σ k, Fin k → Term L n
abbrev Log (L : Scope) (n : Nat) := List (Allocation (L.regions+n))

variable {L : Scope} {n k : Nat}

/-- The remaining number of type arguments and the number of term arguments that can be accepted
while remaining in weak head normal form. -/
private def arity : Prim → Nat × Nat
  | .unitVal | .boolVal _ => (0,0)
  | .caseUnit => (1,1)
  | .caseBool => (1,2)
  | .runST => (1,0)
  | .pure | .newSTRef | .writeSTRef | .modifySTRef | .modifySTRef' | .eqSTRef => (2,1)
  | .bind => (3,2)
  | .readSTRef => (2,0)

inductive Head : Term L n → Nat → Nat → Prop where
  | prim (p) : Head (op p) (arity p).1 (arity p).2
  | fix : Head Fix.fix 1 0
  | get : Head getST 2 1
  | set : Head setST 2 2
  | typeArg {v i j} (A) : Head v (i+1) j → Head (tapp v A) i j
  | arg {v j} (x) : Head v 0 (j+1) → Head (app v x) 0 j

inductive Value : Term L n → Prop where
  | lam (A b) : Value (SystemF.lam A b)
  | location (i) : Value (var i)
  | head {v i j} : Head v i j → Value v

def region (L : Scope) (r : Fin L.regions) : Ty WithST.ops (L.regions+n) :=
  tvar (r.castAdd n)

/-- Replace the first variable opened by `Λ` with a type argument and close the gap in the
subsequent indices. -/
def instantiate {m b : Nat} (h : m ≤ b) (A : Ty WithST.ops m) :
    Fin (b+1) → Ty WithST.ops b := fun i =>
  if h₁ : i.val < m then tvar ⟨i.val, by omega⟩
  else if h₂ : i.val = m then renameTy (Fin.castLE h) A
  else tvar ⟨i.val - 1, by omega⟩

private def weakenLog (h : n ≤ k) (xs : Log L n) : Log L k :=
  xs.map (Allocation.map (renameTy (Fin.castLE (Nat.add_le_add_left h L.regions))))

/-- Move variables opened only in the first argument of `seq` into the local variable interval. In
allocation order this interval precedes inner declarations. `Result.freshNames` fixes
contiguity and the total count, preventing identification with free variables or variables of
another `seq`. -/
private def localLog (base : Nat) (bound : base + (k-n) ≤ n) (xs : Log L k) : Log L n :=
  let ρ : Fin (L.regions+k) → Fin (L.regions+n) := fun i =>
    if hi : i.val < L.regions+n then ⟨i.val,hi⟩
    else ⟨L.regions + base + (i.val - (L.regions+n)), by omega⟩
  xs.map (Allocation.map (renameTy ρ)) ++
    (List.range' base (k-n)).reverse.map Allocation.localType

private def update (strict : Bool) (s A : Ty WithST.ops (L.regions+n)) (ref f : Term L n) :=
  let fx := app (rename id Fin.castSucc f) (var (Fin.last L.cells))
  let write := writeSTRef s A (rename id Fin.castSucc ref) fx
  bindM s A unitTy (readSTRef s A ref) (lam A (if strict then Runtime.seq fx write else write))

mutual
inductive Eval (L : Scope) : {n k : Nat} → Term L n → Log L k → Term L k → Prop where
  | value {n : Nat} {v : Term L n} : Value v → Eval L v [] v
  | tabs {n k : Nat} {e : Term L (n+1)} {xs} {v : Term L k} :
      n+1 ≤ k → Eval L e xs v → Eval L (SystemF.tabs e) xs v
  | typeArg {n : Nat} {e v : Term L n} {xs} (A) :
      Eval L e xs v → Value (tapp v A) → Eval L (tapp e A) xs (tapp v A)
  | specialize {n k : Nat} {e : Term L n} {xs} {v : Term L (k+1)}
      (h : n ≤ k) (A) : Eval L e xs v →
      Eval L (tapp e A)
        (xs.map (Allocation.map (substTy (instantiate (Nat.add_le_add_left h L.regions) A))))
        (subst (instantiate (Nat.add_le_add_left h L.regions) A) var v)
  | function {n k : Nat} {f g : Term L n} {xs ys} {v : Term L k} (x) (h : n ≤ k) :
      ¬ Value f → Eval L f xs g → Eval L (app g x) ys v →
      Eval L (app f x) (ys ++ weakenLog h xs) v
  | beta {n k : Nat} (A) (b : Tm WithST.ops (L.regions+n) (L.cells+1)) (x) {xs} {v : Term L k} :
      Eval L (subst tvar (snoc var x) b) xs v → Eval L (app (lam A b) x) xs v
  | fix {n k : Nat} (A) (f : Term L n) {xs} {v : Term L k} :
      Eval L (app f (app (tapp Fix.fix A) f)) xs v → Eval L (app (tapp Fix.fix A) f) xs v
  | run {n k : Nat} (A) (p : Term L n) (r : Fin L.regions) {xs ys h x} {v : Term L k}
      (le : n ≤ k) :
      Exec L r ⟨0,Fin.elim0⟩ (tapp p (region L r)) xs h x → Eval L x ys v →
      Eval L (runST A p) (ys ++ weakenLog le (xs ++ [.region (L.name r)])) v
  | unitCase {n k : Nat} (A) {e : Term L n} (x) {xs ys} {v : Term L k} (le : n ≤ k) :
      Eval L e xs unitVal → Eval L x ys v →
      Eval L (caseUnit A e x) (ys ++ weakenLog le xs) v
  | boolCase {n k : Nat} (A) {e : Term L n} (x y) (b : Bool) {xs ys} {v : Term L k} (le : n ≤ k) :
      Eval L e xs (boolVal b) → Eval L (if b then x else y) ys v →
      Eval L (caseBool A e x y) (ys ++ weakenLog le xs) v
  | read {n : Nat} (s A) {e : Term L n} {xs} (i) :
      Eval L e xs (var i) → Eval L (readSTRef s A e) xs (app (tapp (tapp getST s) A) (var i))
  | write {n : Nat} (s A) {e : Term L n} {xs} (i x) :
      Eval L e xs (var i) → Eval L (writeSTRef s A e x) xs
        (bindM s (stref s A) unitTy (app (app (tapp (tapp setST s) A) (var i)) x)
          (lam (stref s A) (ret s unitTy unitVal)))
  | modify {n : Nat} (s A) (e f : Term L n) :
      Eval L (modifySTRef s A e f) [] (update false s A e f)
  | modify' {n : Nat} (s A) (e f : Term L n) :
      Eval L (modifySTRef' s A e f) [] (update true s A e f)
  | force {n j k : Nat} {x y : Term L n} {xs ys} {w : Term L j} {v : Term L k}
      (hj : n ≤ j) (hk : n ≤ k) (base : Nat) (bound : base + (j-n) ≤ n) :
      Eval L x xs w → Eval L y ys v →
      Eval L (Runtime.seq x y) (ys ++ weakenLog hk (localLog base bound xs)) v
  | compare {n : Nat} (s A) {x y : Term L n} {xs ys} (i j : Fin L.cells) :
      Eval L x xs (var i) → Eval L y ys (var j) →
      Eval L (eqSTRef s A x y) (ys ++ xs) (boolVal (i == j))

inductive Exec (L : Scope) : {n : Nat} → Fin L.regions → Heap L n → Term L n →
    Log L n → Heap L n → Term L n → Prop where
  | ordinary {n : Nat} {r} {h g : Heap L n} {e v xs ys x} :
      ¬ Value e → Eval L e xs v → Exec L r h v ys g x → Exec L r h e (ys ++ xs) g x
  | pure {n : Nat} (r) (h : Heap L n) (A x) : Exec L r h (ret (region L r) A x) [] h x
  | bind {n : Nat} {r} {h g u : Heap L n} (A B) {e f xs ys x y} :
      Exec L r h e xs g x → Exec L r g (app f x) ys u y →
      Exec L r h (bindM (region L r) A B e f) (ys ++ xs) u y
  | newRef {n : Nat} (r) (h : Heap L n) (A x) (i : Fin L.cells) :
      L.address i = (r,h.1) →
      Exec L r h (newSTRef (region L r) A x) [.cell (L.name r) h.1 A]
        ⟨h.1+1,snoc h.2 x⟩ (var i)
  | get {n : Nat} (r) (h : Heap L n) (A) {e xs} (i) (j : Fin h.1) :
      Eval L e xs (var i) → L.address i = (r,j.val) →
      Exec L r h (app (tapp (tapp getST (region L r)) A) e) xs h (h.2 j)
  | set {n : Nat} (r) (h : Heap L n) (A) {e xs} (x i) (j : Fin h.1) :
      Eval L e xs (var i) → L.address i = (r,j.val) →
      Exec L r h (app (app (tapp (tapp setST (region L r)) A) e) x) xs
        ⟨h.1,fun k => if k = j then x else h.2 k⟩ (var i)
end

/-- Keep names generated so far fresh even for errors in Figure 8. Local type variable
declarations do not occur in error results. -/
def addresses (xs : Log L n) := xs.filterMap Allocation.address

inductive Request (L : Scope) (n : Nat) where
  | eval (e : Term L n)
  | exec (r : Fin L.regions) (h : Heap L n) (e : Term L n)

/-- Values accepting one argument, including both partial applications and values that start
computing on application. -/
inductive Callable : Term L n → Term L n → Prop where
  | partialApp {v x} : Value (app v x) → Callable v x
  | lam (A b x) : Callable (SystemF.lam A b) x
  | fix (A x) : Callable (tapp Fix.fix A) x
  | run (A x) : Callable (tapp (op .runST) A) x
  | unitCase (A e x) : Callable (app (tapp (op .caseUnit) A) e) x
  | boolCase (A e x y) : Callable (app (app (tapp (op .caseBool) A) e) x) y
  | read (s A e) : Callable (op2 .readSTRef s A) e
  | write (s A e x) : Callable (app (op2 .writeSTRef s A) e) x
  | modify (s A e f) : Callable (app (op2 .modifySTRef s A) e) f
  | modify' (s A e f) : Callable (app (op2 .modifySTRef' s A) e) f
  | compare (s A x y) : Callable (app (op2 .eqSTRef s A) x) y

inductive Action (r : Fin L.regions) : Term L n → Prop where
  | pure (A x) : Action r (ret (region L r) A x)
  | bind (A B e f) : Action r (bindM (region L r) A B e f)
  | newRef (A x) : Action r (newSTRef (region L r) A x)
  | get (A e) : Action r (app (tapp (tapp getST (region L r)) A) e)
  | set (A e x) : Action r (app (app (tapp (tapp setST (region L r)) A) e) x)

private def location (v : Term L n) := ∃ i, v = var i
private def present (r : Fin L.regions) (h : Heap L n) (v : Term L n) :=
  ∃ i, v = var i ∧ ∃ j : Fin h.1, L.address i = (r,j.val)

/-- Ordinary evaluation inspects value shapes. Only `getST` and `setST` also inspect addresses in
the store. -/
inductive Inspect : Request L n → Term L n → (Term L n → Prop) → Prop where
  | unitCase (A e x) : Inspect (.eval (caseUnit A e x)) e (· = unitVal)
  | boolCase (A e x y) : Inspect (.eval (caseBool A e x y)) e (fun v => ∃ b, v = boolVal b)
  | read (s A e) : Inspect (.eval (readSTRef s A e)) e location
  | write (s A e x) : Inspect (.eval (writeSTRef s A e x)) e location
  | compare (s A x y) : Inspect (.eval (eqSTRef s A x y)) x location
  | get (r h A e) : Inspect (.exec r h (app (tapp (tapp getST (region L r)) A) e)) e (present r h)
  | set (r h A e x) :
      Inspect (.exec r h (app (app (tapp (tapp setST (region L r)) A) e) x)) e (present r h)

/-- Figure 8. A check must fail after successful premises or a demanded subcomputation must return
an error. Absence of a success derivation alone cannot distinguish errors from divergence. -/
inductive Fault (L : Scope) : {n : Nat} → Request L n → List Address → Prop where
  | tabs {n : Nat} {e : Term L (n+1)} {xs} :
      Fault L (.eval e) xs → Fault L (.eval (SystemF.tabs e)) xs
  | underType {n : Nat} {e : Term L n} {xs} (A) :
      Fault L (.eval e) xs → Fault L (.eval (tapp e A)) xs
  | typeArg {n : Nat} {e v : Term L n} {xs} (A) :
      Eval L e xs v → ¬ Value (tapp v A) → Fault L (.eval (tapp e A)) (addresses xs)
  | underApp {n : Nat} {f : Term L n} {xs} (x) :
      Fault L (.eval f) xs → Fault L (.eval (app f x)) xs
  | openApp {n k : Nat} {f : Term L n} {v : Term L k} {xs} (x) :
      n < k → Eval L f xs v → Fault L (.eval (app f x)) (addresses xs)
  | apply {n : Nat} {f v : Term L n} {xs} (x) :
      Eval L f xs v → ¬ Callable v x → Fault L (.eval (app f x)) (addresses xs)
  | function {n : Nat} {f v : Term L n} {xs ys} (x) :
      ¬ Value f → Eval L f xs v → Fault L (.eval (app v x)) ys →
      Fault L (.eval (app f x)) (ys ++ addresses xs)
  | beta {n : Nat} (A) (b : Tm WithST.ops (L.regions+n) (L.cells+1)) (x) {xs} :
      Fault L (.eval (subst tvar (snoc var x) b)) xs → Fault L (.eval (app (lam A b) x)) xs
  | fix {n : Nat} (A) (f : Term L n) {xs} :
      Fault L (.eval (app f (app (tapp Fix.fix A) f))) xs → Fault L (.eval (app (tapp Fix.fix A) f)) xs
  | run {n : Nat} (A) (p : Term L n) (r) {xs} :
      Fault L (.exec r ⟨0,Fin.elim0⟩ (tapp p (region L r))) xs →
      Fault L (.eval (runST A p)) (xs ++ [.region (L.name r)])
  | result {n : Nat} (A) (p : Term L n) (r) {xs ys h x} :
      Exec L r ⟨0,Fin.elim0⟩ (tapp p (region L r)) xs h x → Fault L (.eval x) ys →
      Fault L (.eval (runST A p)) (ys ++ addresses xs ++ [.region (L.name r)])
  | inspect {n : Nat} {q : Request L n} {e P xs} :
      Inspect q e P → Fault L (.eval e) xs → Fault L q xs
  | openValue {n k : Nat} {q : Request L n} {e P xs} {v : Term L k} :
      Inspect q e P → n < k → Eval L e xs v → Fault L q (addresses xs)
  | mismatch {n : Nat} {q : Request L n} {e P xs} {v : Term L n} :
      Inspect q e P → Eval L e xs v → ¬ P v → Fault L q (addresses xs)
  | unitCase {n : Nat} (A) {e x : Term L n} {xs ys} :
      Eval L e xs unitVal → Fault L (.eval x) ys →
      Fault L (.eval (caseUnit A e x)) (ys ++ addresses xs)
  | boolCase {n : Nat} (A) {e : Term L n} (x y b) {xs ys} :
      Eval L e xs (boolVal b) → Fault L (.eval (if b then x else y)) ys →
      Fault L (.eval (caseBool A e x y)) (ys ++ addresses xs)
  | left {n : Nat} (s A) {x y : Term L n} {xs} (i) {ys} :
      Eval L x xs (var i) → Fault L (.eval y) ys →
      Fault L (.eval (eqSTRef s A x y)) (ys ++ addresses xs)
  | right {n k : Nat} (s A) {x y : Term L n} {xs ys} (i) {v : Term L k} :
      Eval L x xs (var i) → Eval L y ys v → (n ≠ k ∨ ¬ location v) →
      Fault L (.eval (eqSTRef s A x y)) (addresses ys ++ addresses xs)
  | force {n : Nat} {x y : Term L n} {xs} :
      Fault L (.eval x) xs → Fault L (.eval (Runtime.seq x y)) xs
  | second {n k : Nat} {x y : Term L n} {xs ys} {v : Term L k} :
      Eval L x xs v → Fault L (.eval y) ys →
      Fault L (.eval (Runtime.seq x y)) (ys ++ addresses xs)
  | ordinary {n : Nat} (r h) {e : Term L n} {xs} :
      Fault L (.eval e) xs → Fault L (.exec r h e) xs
  | openAction {n k : Nat} (r h) {e : Term L n} {v : Term L k} {xs} :
      n < k → Eval L e xs v → Fault L (.exec r h e) (addresses xs)
  | action {n : Nat} (r h) {e v : Term L n} {xs} :
      Eval L e xs v → ¬ Action r v → Fault L (.exec r h e) (addresses xs)
  | execute {n : Nat} (r h) {e v : Term L n} {xs ys} :
      ¬ Value e → Eval L e xs v → Fault L (.exec r h v) ys →
      Fault L (.exec r h e) (ys ++ addresses xs)
  | bind {n : Nat} {r h} (A B) {e f : Term L n} {xs} :
      Fault L (.exec r h e) xs → Fault L (.exec r h (bindM (region L r) A B e f)) xs
  | continuation {n : Nat} {r h g} (A B) {e f : Term L n} {xs ys x} :
      Exec L r h e xs g x → Fault L (.exec r g (app f x)) ys →
      Fault L (.exec r h (bindM (region L r) A B e f)) (ys ++ addresses xs)
end Instrumented
end Languages.SystemF.WithST
