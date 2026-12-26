import Languages.SystemFC.API.ST.Syntax

/-! Local stores and typing. Store types and cell contents have equal lengths. During execution,
store declarations type locations. At exit move cell types to dynamic declarations and check
location type annotations against those same declarations. -/
namespace Languages.SystemFC.ST
open ETS ETS.Binding Kind Role

open ST.Runtime Judgment
variable {E : Syntax} {n u m : Nat}
abbrev Heap (E : Syntax) (n u m : Nat) :=
  Σ size : Nat, (Fin size → Ty E n) × (Fin size → Tm E n u m)
abbrev State (E : Syntax) (n u m : Nat) := Heap E n u m × Tm E n u m
def nilHeap : Heap E n u m := ⟨0,Fin.elim0,Fin.elim0⟩
def allocate (h : Heap E n u m) (A : Ty E n) (x : Tm E n u m) : Heap E n u m :=
  ⟨h.1+1, snoc h.2.1 A,snoc h.2.2 x⟩
def update (h : Heap E n u m) (i : Fin h.1) (x : Tm E n u m) : Heap E n u m :=
  ⟨h.1,h.2.1,fun j => if i = j then x else h.2.2 j⟩
variable [Signature.Path ST.ops E]
def configGoal (r : Nat) (z : State E n u m) : Subject E n u m :=
  machine r z.1.1 z.1.2.1 z.1.2.2 z.2
def extendStore (Γ : Env E n u m) (r : Nat) {size} (ts : Fin size → Ty E n) :=
  Env.localDecl Γ (storeSig r size ts)
def unused (Γ : Env E n u m) (r : Nat) : Prop :=
  ∀ size (ts : Fin size → Ty E n), storeSig r size ts ∉ Γ.localDecls

variable [Signature.Path Runtime.ops E]

def closeRun (r : Nat) (z : State E n u m) : Tm E n u m :=
  run r z.1.1 z.1.2.1 z.1.2.2 z.2

/-- Σ of Figure 7. Active declarations belong to heaps. Retain all cell types in allocation order
after exit. The first `visible` entries of `ks` are type variables in evaluation; the rest are
locals closed by `seq`. -/
inductive RegionDecl (E : Syntax) where
  | live
  | retired {k : Nat} (ks : Fin k → Kind) (visible : Fin (k+1)) (cells : List (Ty E k))

abbrev World (E : Syntax) := List (RegionDecl E)

namespace World
variable {P : Syntax}
local notation "S" => (P ⊕ₛ Runtime.ops)

/-- Outer region names also occur in the types of cells already allocated inside. -/
def finish (w : World S) (r : Nat) (ks : Fin n → Kind) (ts : Fin size → Ty S n) : World S :=
  (w.set r (.retired ks (Fin.last n) (List.ofFn ts))).map fun
    | .live => .live
    | .retired kinds d xs => .retired kinds d (xs.map (retire r))

/-- Substitute the same type argument into the body of `Λ` and declarations of cells allocated
there. Close the one-index gap for nested binders and local variables of `seq`. -/
def specialize (w : World E) (A : Ty E n) : World E :=
  w.map fun
    | .live => .live
    | .retired (k := 0) ks d xs => .retired ks d xs
    | .retired (k := k+1) ks d xs =>
      if h : n < d.val then
        let σ : Fin (k+1) → Ty E k := fun i =>
          if l : i.val < n then tvar ⟨i.val,by omega⟩
          else if _eq : i.val = n then renameTy (Fin.castLE (by omega)) A
          else tvar ⟨i.val-1,by omega⟩
        .retired (k := k) (fun i => ks (if i.val < n then i.castSucc else i.succ))
          ⟨d.val-1,by omega⟩ (xs.map (substTy σ))
      else .retired ks d xs

def «seal» (w : World E) (n : Nat) : World E :=
  w.map fun
    | .live => .live
    | .retired ks d xs => .retired ks ⟨min n d.val, Nat.lt_of_le_of_lt (Nat.min_le_right ..) d.isLt⟩ xs

def issued (w : World E) : Region → Prop
  | .live r => w[r]? = some .live
  | .retired r => ∃ k ks d xs, w[r]? = some (.retired (k := k) ks d xs)

/-- Location types must be weakenings of declarations. `depth` counts scopes opened by the
evaluation context, excluding binders under unevaluated lambdas or branches. -/
def lookup (w : World E) (depth r i : Nat) : Option (Ty E n) := do
  let .retired (k := k) _ d xs ← w[r]? | none
  guard (d.val = k ∧ k ≤ depth)
  if h : k ≤ n then return renameTy (Fin.castLE h) (← xs[i]?)
  else none
end World

/-- An unexecuted `runST` is a term, but terms exclude active heaps. `locTy` specifies types of
active locations; dynamic declarations specify those in retired regions. -/
def plain {P : Syntax} (w : World (P ⊕ₛ Runtime.ops)) (depth : Nat) {i}
    (t : Tree (SystemFC.ops ⊕ₛ P ⊕ₛ Runtime.ops).container i) : Prop :=
  match i,t with
  | ⟨.ty,_⟩, .node (.inr (.inr (.inr (.region s)))) _ => World.issued w s
  | ⟨.tm,γ⟩, .node (.inr (.inr (.inr (.loc s j)))) f =>
      (match s with
       | .live r => w[r]? = some .live
       | .retired r => World.lookup w depth r j (n := γ .ty trivial) = some (inScope (f ()))) ∧
      plain w depth (f ())
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) _ => False
  | ⟨_,_⟩, .node _ f => ∀ j, plain w depth (f j)
termination_by structural t

inductive Rule (E : Syntax) [Signature.Path ST.ops E] where
  | primTy (n u m : Nat) (Γ : Env E n u m) (p : Prim)
  | stateEq (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (s A t B : Ty E n)
  | resultEq (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) (s A t B : Ty E n)
  | ctxRegion (size : Nat) (n u m : Nat) (Γ : Env E n u m) (r : Nat) (ts : Fin size → Ty E n)
    (_ : (unused Γ r))
  | regionTy (size : Nat) (n u m : Nat) (Γ : Env E n u m) (r : Nat) (ts : Fin size → Ty E n)
    (_ : (storeSig r size ts ∈ Γ.localDecls))
  | locTy (size : Nat) (i : Fin size) (n u m : Nat) (Γ : Env E n u m) (r : Nat) (ts : Fin size → Ty E n)
    (_ : (storeSig r size ts ∈ Γ.localDecls))
  | execTy (size : Nat) (n u m : Nat) (Γ : Env E n u m) (r : Nat) (ts : Fin size → Ty E n)
    (xs : Fin size → Tm E n u m) (e : Tm E n u m) (A : Ty E n) (_ : (unused Γ r))
  | runTy (n u m : Nat) (Γ : Env E n u m) (r size : Nat) (e : Tm E n u m)
    (A : Ty E n) (ts : Fin size → Ty E n) (xs : Fin size → Tm E n u m)
  | retiredTy (n u m r : Nat) (Γ : Env E n u m)
  | retiredLocTy (n u m r i : Nat) (Γ : Env E n u m) (A : Ty E n)
  | getTy (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m)
  | setTy (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x y : Tm E n u m)
  | seqTy (n u m : Nat) (Γ : Env E n u m) (x y : Tm E n u m) (A B : Ty E n)

def typing : Rule E → IC (Judgment E)
  | .primTy _ _ _ Γ p => [valid Γ] ─── has Γ (op p) (renameTy Fin.elim0 (scheme p))
  | .stateEq _ _ _ Γ g s A t B => [coEq Γ g R (st s A) (st t B)] ─── coEq Γ (stateCo g) N s t
  | .resultEq _ _ _ Γ g s A t B => [coEq Γ g R (st s A) (st t B)] ─── coEq Γ (resultCo g) R A B
  | .ctxRegion size _ _ _ Γ r ts _ =>
    -- Cell types may refer to their own region. Type formation does not require the cell declaration itself.
    IC.inferEach ((IC.positions [valid Γ]).append
      ⟨Fin size, fun i => kind (extendStore Γ r (size := 0) Fin.elim0) (ts i) star⟩)
      (valid (extendStore Γ r ts))
  | .regionTy _ _ _ _ Γ r _ _ => [valid Γ] ─── kind Γ (region (.live r)) star
  | .locTy _ i _ _ _ Γ r ts _ =>
    [kind Γ (ts i) star] ─── has Γ (loc (.live r) i.val (ts i)) (stref (region (.live r)) (ts i))
  | .execTy size _ _ _ Γ r ts xs e A _ =>
    IC.inferEach ((IC.positions [has (extendStore Γ r ts) e (st (region (.live r)) A)]).append
      ⟨Fin size, fun i => has (extendStore Γ r ts) (xs i) (ts i)⟩)
      (extra Γ (machine r size ts xs e) A)
  | .runTy _ _ _ Γ r size e A ts xs =>
    [extra Γ (machine r size ts xs e) A, kind Γ A star] ─── has Γ (run r size ts xs e) A
  | .retiredTy _ _ _ r Γ => [valid Γ] ─── kind Γ (region (.retired r)) star
  | .retiredLocTy _ _ _ r i Γ A =>
    [kind Γ A star] ─── has Γ (loc (.retired r) i A) (stref (region (.retired r)) A)
  | .getTy _ _ _ Γ s A x => [has Γ x (stref s A)] ─── has Γ (getST s A x) (st s A)
  | .setTy _ _ _ Γ s A x y =>
    [has Γ x (stref s A), has Γ y A] ─── has Γ (setST s A x y) (st s (stref s A))
  | .seqTy _ _ _ Γ x y A B => [has Γ x A, has Γ y B] ─── has Γ (Runtime.seq x y) B

end Languages.SystemFC.ST
