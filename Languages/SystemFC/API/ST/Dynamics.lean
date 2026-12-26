import Languages.SystemFC.API.ST.Store

/-! `exec` evaluates a store and term together. `ordinary` and `underRun` connect base evaluation
to local store evaluation. -/
namespace Languages.SystemFC.ST
open ETS ETS.Binding Kind Role

open ST.Runtime Judgment
variable {E : Syntax}

inductive Local (E : Syntax) where
  | exec (n u m : Nat) (Γ : Env E n u m) (r : Nat)

abbrev Mode (E : Syntax) := SystemFC.Mode E ⊕ Local E
abbrev Config (E : Syntax) : Mode E → Type :=
  Sum.elim (SystemFC.Config E) fun | .exec n u m _ _ => State E n u m
abbrev Spec (E : Syntax) : Mode E → Type :=
  Sum.elim (SystemFC.Spec E) fun | .exec n _ _ _ _ => Ty E n

abbrev eval (n u m) (Γ : Env E n u m) : Mode E := .inl (.eval n u m Γ)
abbrev val (n u m) (Γ : Env E n u m) : Mode E := .inl (.val n u m Γ)
abbrev exec (n u m) (Γ : Env E n u m) (r : Nat) : Mode E := .inr (.exec n u m Γ r)

variable [Signature.Path ST.ops E] [Signature.Path Runtime.ops E]

def typingJudgment : ∀ i, Config E i → Spec E i → Judgment E
  | .inl i => SystemFC.typingJudgment E i
  | .inr (.exec _ _ _ Γ r) => fun z A => extra Γ (configGoal r z) A

inductive FinalRule (E : Syntax) where
  | primV (n u m : Nat) (p : Prim) (Γ : Env E n u m)
  | oneTy (n u m : Nat) (p : Prim) (Γ : Env E n u m) (A : Ty E n)
  | twoTy (n u m : Nat) (p : Prim) (Γ : Env E n u m) (s A : Ty E n)
    (_ : p ≠ .runST)
  | bindTy (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (B : Ty E n)
  | partialBind (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (B : Ty E n) (x : Tm E n u m)
  | partialRef (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m) (p : Prim)
    (_ : p = .writeSTRef ∨ p = .modifySTRef ∨ p = .modifySTRef' ∨ p = .eqSTRef)
  | pureV (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m)
  | bindV (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (B : Ty E n) (x f : Tm E n u m)
  | newV (n u m : Nat) (Γ : Env E n u m) (A s : Ty E n) (x : Tm E n u m)
  | getV (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m)
  | setV (n u m : Nat) (Γ : Env E n u m) (s A : Ty E n) (x y : Tm E n u m)
  | locV (n u m : Nat) (r : Region) (i : Nat) (Γ : Env E n u m) (A : Ty E n)
  | execDone (n u m r : Nat) (Γ : Env E n u m) (h : ST.Heap E n u m) (A : Ty E n) (x : Tm E n u m)

def finalRules : FinalRule E → IC (Sigma (Config E))
  | .primV n u m p Γ => [] ─── ⟨val n u m Γ, op p⟩
  | .oneTy n u m p Γ A => [] ─── ⟨val n u m Γ, tapp (op p) A⟩
  | .twoTy n u m p Γ s A _ => [] ─── ⟨val n u m Γ, op2 p s A⟩
  | .bindTy n u m Γ s A B => [] ─── ⟨val n u m Γ, tapp (op2 .bind s A) B⟩
  | .partialBind n u m Γ s A B x => [] ─── ⟨val n u m Γ, app (tapp (op2 .bind s A) B) x⟩
  | .partialRef n u m Γ s A x p _ => [] ─── ⟨val n u m Γ, app (op2 p s A) x⟩
  | .pureV n u m Γ s A x => [] ─── ⟨val n u m Γ, ret s A x⟩
  | .bindV n u m Γ s A B x f => [] ─── ⟨val n u m Γ, bindM s A B x f⟩
  | .newV n u m Γ A s x => [] ─── ⟨val n u m Γ, newSTRef A s x⟩
  | .getV n u m Γ s A x => [] ─── ⟨val n u m Γ, getST s A x⟩
  | .setV n u m Γ s A x y => [] ─── ⟨val n u m Γ, setST s A x y⟩
  | .locV n u m r i Γ A => [] ─── ⟨val n u m Γ, loc r i A⟩
  | .execDone n u m r Γ h A x => [] ─── ⟨exec n u m Γ r, (h, ret (region (.live r)) A x)⟩

/-- Pattern matching and reference comparison ignore outer casts on values. The base rule `sTrans`
composes consecutive casts. -/
inductive Matches {n u m} (v : Tm E n u m) : Tm E n u m → Prop where
  | bare : Matches v v
  | cast (g) : Matches v (castTm v g)

/-- State type condition of `doST` in Figure 7. Inside a cast, a type family application, for
example, may be nominally equal to the active state type. Equality is independent of cell
contents and count. -/
def sameState (Holds : Judgment E → Prop) (Γ : Env E n u m) (r : Nat) (s : Ty E n) : Prop :=
  ∃ g, Holds (.coEq (extendStore Γ r (size := 0) Fin.elim0) g N (region (.live r)) s)

inductive Frame (E : Syntax) [Signature.Path ST.ops E] [Signature.Path Runtime.ops E]
    (Holds : Judgment E → Prop) :
    Mode E → Mode E → Type where
  | underRun (n u m r : Nat) (Γ : Env E n u m) :
    Frame E Holds (exec n u m Γ r) (eval n u m Γ)
  | ordinary (n u m r : Nat) (Γ : Env E n u m) (h : Heap E n u m) :
    Frame E Holds (eval n u m (extendStore Γ r h.2.1)) (exec n u m Γ r)
  | underBind (n u m r : Nat) (Γ : Env E n u m) (s A B : Ty E n) (f : Tm E n u m)
      (_ : sameState Holds Γ r s) :
    Frame E Holds (exec n u m Γ r) (exec n u m Γ r)
  | underCast (n u m r : Nat) (Γ : Env E n u m) (g : Co E n u) :
    Frame E Holds (exec n u m Γ r) (exec n u m Γ r)
  | matchRead (Γ : Env E n u m) (s A : Ty E n) : Frame E Holds (eval n u m Γ) (eval n u m Γ)
  | matchWrite (Γ : Env E n u m) (s A : Ty E n) (y : Tm E n u m) : Frame E Holds (eval n u m Γ) (eval n u m Γ)
  | forceGet (Γ : Env E n u m) (r : Nat) (h : Heap E n u m) (s A : Ty E n)
      (_ : sameState Holds Γ r s) :
    Frame E Holds (eval n u m (extendStore Γ r h.2.1)) (exec n u m Γ r)
  | forceSet (Γ : Env E n u m) (r : Nat) (h : Heap E n u m) (s A : Ty E n) (y : Tm E n u m)
      (_ : sameState Holds Γ r s) :
    Frame E Holds (eval n u m (extendStore Γ r h.2.1)) (exec n u m Γ r)
  | eqLeft (Γ : Env E n u m) (s A : Ty E n) (y : Tm E n u m) : Frame E Holds (eval n u m Γ) (eval n u m Γ)
  | eqRight (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m)
    (_ : ∃ r i B, Matches (loc r i B) x) : Frame E Holds (eval n u m Γ) (eval n u m Γ)
  | seqFirst (Γ : Env E n u m) (y : Tm E n u m) : Frame E Holds (eval n u m Γ) (eval n u m Γ)

def fill {Holds : Judgment E → Prop} : ∀ {i j}, Frame E Holds i j → Config E i → Config E j
  | _,_,.underRun _ _ _ r _ => closeRun r
  | _,_,.ordinary _ _ _ _ _ h => fun e => (h,e)
  | _,_,.underBind _ _ _ _ _ s A B f _ => fun z => (z.1,bindM s A B z.2 f)
  | _,_,.underCast _ _ _ _ _ g => fun z => (z.1,castTm z.2 g)
  | _,_,.matchRead _ s A => readSTRef s A
  | _,_,.matchWrite _ s A y => fun e => writeSTRef s A e y
  | _,_,.forceGet _ _ h s A _ => fun e => (h,getST s A e)
  | _,_,.forceSet _ _ h s A y _ => fun e => (h,setST s A e y)
  | _,_,.eqLeft _ s A y => fun e => eqSTRef s A e y
  | _,_,.eqRight _ s A x _ => eqSTRef s A x
  | _,_,.seqFirst _ y => fun e => Runtime.seq e y

/-- Expand `let x' = f x` from `Data.STRef` by name. Only strict update demands weak head normal
form of `x'` before writing. -/
def updateBody (beforeWrite : Tm E n u (m+1) → Tm E n u (m+1) → Tm E n u (m+1))
    (s A : Ty E n) (ref f : Tm E n u m) :=
  let weaken := subst tvar cvar (fun i : Fin m => var i.castSucc)
  let x := app (weaken f) (var (Fin.last m))
  bindM s A unitTy (readSTRef s A ref) (lam A (beforeWrite x (writeSTRef s A (weaken ref) x)))

section
variable {P : Syntax} [Signature.Path ST.ops (P ⊕ₛ Runtime.ops)]
local notation "E" => (P ⊕ₛ Runtime.ops)

/-- Dynamic declarations change with root reductions. Type application instantiates declarations
only at `sTBeta`; `sTPush` retains the body's type variable. `seq` closes type variables
specific to its first argument. -/
def World.afterEval (w : World E) (Γ : Env E n u m) : Tm E n u m → World E
  | .node (.inr (.inr (.inr (.run r size)))) cs =>
      World.finish w r Γ.types (fun j : Fin size => inScope (cs (.inl j)))
  | .node (.inr (.inl .tapp)) cs =>
      match cs true with
      | .node (.inr (.inl (.tabs _))) _ => World.specialize w (n := n) (inScope (cs false))
      | _ => w
  | .node (.inr (.inr (.inr .seq))) _ => World.seal w n
  | _ => w

def World.afterRoot (w : World E) : ∀ i, Config E i → World E
  | .inl (.eval _ _ _ Γ), e => World.afterEval w Γ e
  | .inl .top, _ | .inl (.val ..), _ | .inr _, _ => w

/-- Check intermediate configurations too under a single Σ. Active regions correspond bijectively
to store declarations at evaluation positions. Check retired declarations even when no
location appears in the result. -/
def World.scoped (w : World E) (Holds : Judgment E → Prop) (Γ : Env E n u m) : Prop :=
  (∀ j, plain w n (Γ.terms j)) ∧ (∀ j, plain w n (Γ.cos j).ty) ∧
  (∀ r, w[r]? = some .live ↔ ¬ unused Γ r) ∧
  (∀ r size (ts : Fin size → Ty E n), storeSig r size ts ∈ Γ.localDecls →
    ∀ j, plain w n (ts j)) ∧
  ∀ k (ks : Fin k → Kind) d xs, RegionDecl.retired ks d xs ∈ w →
    (∀ i : Fin d.val, ∃ h : i.val < n, ks ⟨i.val,by omega⟩ = Γ.types ⟨i.val,h⟩) ∧
    let Δ := w.zipIdx.foldl (fun env entry => match entry with
      | (.live,r) => extendStore env r (size := 0) Fin.elim0
      | (.retired ..,_) => env) (typeContext ks)
    ∀ A ∈ xs, plain w k A ∧ Holds (.kind Δ A star)

def atFocus (w : World E) (Holds : Judgment E → Prop) : ∀ i, Config E i → Prop
  | .inl .top, _ => World.scoped w Holds .empty
  | .inl (.eval _ _ _ Γ), _ | .inl (.val _ _ _ Γ), _ => World.scoped w Holds Γ
  | .inr (.exec _ _ _ Γ r), (h,_) => World.scoped w Holds (extendStore Γ r h.2.1)

/-- An ordinary evaluation term from Figure 7, or one heap and action. -/
def unstacked (w : World E) : ∀ i, Config E i → Prop
  | .inl .top, x => plain w 0 x
  | .inl (.eval n ..), x | .inl (.val n ..), x => plain w n x
  | .inr (.exec n _ _ _ r), (⟨_,ts,xs⟩,e) =>
      w[r]? = some .live ∧ (∀ i, plain w n (ts i) ∧ plain w n (xs i)) ∧ plain w n e

/-- Represent nested evaluation judgments of Figure 7 by composed frames. The universal condition
on `wrap` excludes frames with another heap outside the hole. Only `underRun` pushes a heap.
Only `underTabs` increases the type variables available to declarations. -/
inductive Stack {F : Mode E → Mode E → Type}
    (plugFrame : ∀ {i j}, F i j → Config E i → Config E j) (Holds : Judgment E → Prop) (w : World E) :
    ∀ i, Config E i → Prop where
  | focus {i x} : unstacked w i x → atFocus w Holds i x → Stack plugFrame Holds w i x
  | wrap {i j x} (f : F i j) :
      (∀ y, unstacked w i y → unstacked w j (plugFrame f y)) →
      Stack plugFrame Holds w i x → Stack plugFrame Holds w j (plugFrame f x)
  | underRun {Γ : Env E n u m} {r z} :
      Stack plugFrame Holds w (exec n u m Γ r) z →
      Stack plugFrame Holds w (eval n u m Γ) (closeRun r z)
  | underTabs {Γ : Env E n u m} {k v} :
      Stack plugFrame Holds w (eval (n+1) u m (.ty Γ k)) v →
      Stack plugFrame Holds w (eval n u m Γ) (tabs k v)

/-- Number the fresh region names of Figure 7 in generation order. The length of the dynamic
declarations determines the next ID. When state types are nominally equal, even the evidence
converting an allocated location to the required type may use only issued region names. -/
inductive Allocation (Holds : Judgment E → Prop) :
    ∀ i, World E × Config E i → World E × Config E i → Prop where
  | enter (w : World E) (Γ : Env E n u m) (A : Ty E n) (x : Tm E n u m)
    (_ : unused Γ w.length) :
    Allocation Holds (eval n u m Γ) (w,runST A x)
      (w ++ [.live],closeRun w.length (nilHeap, tapp x (region (.live w.length))))
  | newAtEqualState (w : World E) (h : Heap E n u m) (Γ : Env E n u m) (r : Nat)
    (s A : Ty E n) (x : Tm E n u m) (g : Co E n u)
    (_ : s ≠ region (.live r)) (_ : plain w n g)
    (_ : Holds (.coEq (extendStore Γ r h.2.1) g N (region (.live r)) s)) :
    Allocation Holds (exec n u m Γ r) (w,h,newSTRef A s x)
      (w,allocate h A x,ret s (stref s A) (castTm (loc (.live r) h.1 A)
        (tyConCo 2 refHead (snoc (fun _ => g) (sub (refl A))))))

inductive Root (Holds : Judgment E → Prop) (Final : ∀ i, Config E i → Prop) :
    ∀ i, Config E i → Config E i → Prop where
  | exit (r : Nat) (Γ : Env E n u m) (h : ST.Heap E n u m) (A : Ty E n) (x : Tm E n u m) :
    Root Holds Final (eval n u m Γ) (closeRun r (h, ret (region (.live r)) A x)) (retire r x)
  | bindPure (n u m r : Nat) (Γ : Env E n u m) (h : ST.Heap E n u m)
    (s A B : Ty E n) (x f : Tm E n u m) (_ : sameState Holds Γ r s) :
    Root Holds Final (exec n u m Γ r)
      (h, bindM s A B (ret s A x) f) (h, app f x)
  | newRef (n u m : Nat) (h : Heap E n u m) (Γ : Env E n u m) (r : Nat) (A : Ty E n) (x : Tm E n u m) :
    Root Holds Final (exec n u m Γ r)
      (h, newSTRef A (region (.live r)) x)
      (allocate h A x, ret (region (.live r)) (stref (region (.live r)) A) (loc (.live r) h.1 A))
  /-- The `GHC.STRef` source matches the reference before returning an action. `writeSTRef` discards
  the result of `setST` in Figure 7 and returns `()`. -/
  | read (Γ : Env E n u m) (s A : Ty E n) (x : Tm E n u m)
      (_ : ∃ r i B, Matches (loc r i B) x) :
    Root Holds Final (eval n u m Γ) (readSTRef s A x) (getST s A x)
  | write (Γ : Env E n u m) (s A : Ty E n) (x y : Tm E n u m)
      (_ : ∃ r i B, Matches (loc r i B) x) :
    Root Holds Final (eval n u m Γ) (writeSTRef s A x y)
      (bindM s (stref s A) unitTy (setST s A x y) (lam (stref s A) (ret s unitTy unitVal)))
  | get (n u m : Nat) (h : Heap E n u m) (i : Fin h.1) (Γ : Env E n u m) (r : Nat) :
    Root Holds Final (exec n u m Γ r)
      (h, getST (region (.live r)) (h.2.1 i) (loc (.live r) i.val (h.2.1 i)))
      (h, ret (region (.live r)) (h.2.1 i) (h.2.2 i))
  | set (n u m : Nat) (h : Heap E n u m) (i : Fin h.1) (Γ : Env E n u m) (r : Nat) (y : Tm E n u m) :
    Root Holds Final (exec n u m Γ r)
      (h, setST (region (.live r)) (h.2.1 i) (loc (.live r) i.val (h.2.1 i)) y)
      (update h i y, ret (region (.live r)) (stref (region (.live r)) (h.2.1 i)) (loc (.live r) i.val (h.2.1 i)))
  | castPure (n u m : Nat) (h : Heap E n u m) (Γ : Env E n u m) (r : Nat) (s A : Ty E n) (x : Tm E n u m)
    (g : Co E n u) (t B : Ty E n) (_ : Holds (.coEq (extendStore Γ r h.2.1) g R (st s A) (st t B))) :
    Root Holds Final (exec n u m Γ r) (h, castTm (ret s A x) g)
      (h, ret t B (castTm x (resultCo g)))
  | castGet (Γ : Env E n u m) (r : Nat) (h : Heap E n u m) (i : Fin h.1) (t B : Ty E n) (g : Co E n u)
    (_ : Holds (.coEq (extendStore Γ r h.2.1) g R (stref (region (.live r)) (h.2.1 i)) (stref t B))) :
    Root Holds Final (exec n u m Γ r)
      (h, getST t B (castTm (loc (.live r) i.val (h.2.1 i)) g))
      (h, ret t B (castTm (h.2.2 i) (nth 2 g)))
  | castSet (Γ : Env E n u m) (r : Nat) (h : Heap E n u m) (i : Fin h.1) (t B : Ty E n)
    (g : Co E n u) (y : Tm E n u m)
    (_ : Holds (.coEq (extendStore Γ r h.2.1) g R (stref (region (.live r)) (h.2.1 i)) (stref t B))) :
    Root Holds Final (exec n u m Γ r)
      (h, setST t B (castTm (loc (.live r) i.val (h.2.1 i)) g) y)
      (update h i (castTm y (sym (nth 2 g))), ret t (stref t B) (castTm (loc (.live r) i.val (h.2.1 i)) g))
  | modify (Γ : Env E n u m) (s A : Ty E n) (ref f : Tm E n u m) :
    Root Holds Final (eval n u m Γ) (modifySTRef s A ref f) (updateBody (fun _ y => y) s A ref f)
  | modify' (Γ : Env E n u m) (s A : Ty E n) (ref f : Tm E n u m) :
    Root Holds Final (eval n u m Γ) (modifySTRef' s A ref f) (updateBody Runtime.seq s A ref f)
  | force (Γ : Env E n u m) (x y : Tm E n u m) (_ : Final (eval n u m Γ) x) :
    Root Holds Final (eval n u m Γ) (Runtime.seq x y) y
  | compare (Γ : Env E n u m) (s A : Ty E n) (x y : Tm E n u m) (r t : Region) (i j : Nat) (B C : Ty E n)
    (_ : Matches (loc r i B) x) (_ : Matches (loc t j C) y) :
    Root Holds Final (eval n u m Γ) (eqSTRef s A x y) (boolVal (decide (r = t ∧ i = j)))

def component : Fragment (Judgment E) (Config E) where
  rules := IC.collect typing
  values _ := IC.collect finalRules
  Frame h _ := Frame E h
  fill _ _ := fill
  root h v _ _ := Root h v
end

end Languages.SystemFC.ST
