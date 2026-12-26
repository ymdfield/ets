import Languages.SystemF.Safety.Base
import Languages.SystemF.Safety.Demand
import Languages.SystemF.Safety.Issued

/-! Moggi & Sabry §6.4. Safety of instrumented evaluation and correspondence of finite evaluations
before and after erasure. `∆` represents free type variables; `Σ` declares regions and
locations. Represent type abstractions opened during evaluation by `∆′` and append new region
and location declarations to `Σ`. Instrumented `err` corresponds to `Fault`; erased `err` to a
stuck nonfinal configuration. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST ST.Runtime ST.Erased

private def has {n m} (Γ : Env WithST.ops n m) (e : Tm WithST.ops n m) (A : Ty WithST.ops n) :=
  Derives WithST.staticRules (.annotated (.has Γ e A))

/-- Type all locations in a single dynamic environment at the theorem's input and output. Exclude
intermediate stores and independent local declarations from result typing. -/
def boundary : ∀ {i}, Tree (SystemF.ops ⊕ₛ WithST.ops).container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,_⟩, .node a c =>
    (match a with
      | .inr (.inr (.inr (.run ..))) | .inr (.inr (.inr (.hide _))) => False
      | _ => True) ∧ ∀ j, boundary (c j)
termination_by structural _ t => t

def declared (D : Runtime.Scope) (next : Nat) : Prop :=
  (∀ i, D.name i < next) ∧ (∀ i j, D.name i = D.name j → i = j) ∧
  (∀ i j, D.address i = D.address j → i = j)

private def addRegion (D : Runtime.Scope) (r : Nat) : Runtime.Scope where
  regions := D.regions + 1
  name := snoc D.name r
  cells := D.cells
  address i := ((D.address i).1.castSucc,(D.address i).2)

private def addCell (D : Runtime.Scope) (p : Fin D.regions × Nat) : Runtime.Scope where
  regions := D.regions
  name := D.name
  cells := D.cells + 1
  address := snoc D.address p

/-- Only `enter` advances the next region ID; only `newRef` extends the local store. Root
reductions capture even nested allocations invisible outside the context. The newest entry
comes first. -/
private def record : ∀ i, Config i → Config i → List Address → List Address
  | .start, _, _, xs => xs
  | .eval, (n,_), (m,_), xs => if n < m then .region n :: xs else xs
  | .exec r, (_,h,_), (_,g,_), xs => if h.1 < g.1 then .cell r h.1 :: xs else xs

/-- Embed dynamic environment `∆,Σ` into instrumented evaluation's `Σfinal,∆`. Type arguments
cannot refer to regions not yet generated. -/
private def embedTypes (n : Nat) {k cap : Nat} (h : k ≤ cap) : Fin (n+k) → Fin (cap+n) :=
  Fin.addCases (Fin.natAdd cap) (fun i => (i.castLE h).castAdd n)

private def restore {n} {L : Runtime.Scope} (e : Instrumented.Term L n) :
    Body WithST.ops n 0 L :=
  rename (Fin.addCases (Fin.natAdd n) (fun i => i.castAdd L.regions)) (Fin.natAdd 0) e

/-- Reserve binding sites specific to `seq` before ordinary type variables, preserving region
indices. -/
private def reserve (a n k : Nat) : Fin (n+k) → Fin (a+n+k) :=
  Fin.addCases (fun i => (Fin.natAdd a i).castAdd k) (Fin.natAdd (a+n))

/-- Notations 5.5 and 6.2. Append one declaration to `Σ` per stage. A location's content type `A`
refers only to regions then present and matches the instrumented trace when moved into the
final scope. `allowed` specifies which existing regions can gain addresses. The counters track
the next region name and the number of local type variables used for `seq`. -/
def extensions {n : Nat} (cap : Nat) (allowed : Nat → Prop) (next : Nat) (D : Runtime.Scope)
    (W : StoreTy WithST.ops n D) :
    IC (List (Allocation (cap+n)) × Nat × Nat × (Σ L : Runtime.Scope, StoreTy WithST.ops n L)) :=
  (⋃ᵢ _valid : PLift (declared D next), [] ─── ([],next,0,⟨D,W⟩)) ⊕ᵢ
  (⋃ᵢ xs : List (Allocation (cap+n)), ⋃ᵢ s : Nat, ⋃ᵢ a : Nat,
    ⋃ᵢ L : Runtime.Scope, ⋃ᵢ U : StoreTy WithST.ops n L,
    ([(xs,s,a,⟨L,U⟩)] ─── (.localType a :: xs,s,a+1,⟨L,U⟩)) ⊕ᵢ
    ([(xs,s,a,⟨L,U⟩)] ─── (.region s :: xs,s+1,a,⟨addRegion L s,fun i => renameTy Fin.castSucc (U i)⟩)) ⊕ᵢ
    (⋃ᵢ p : Fin L.regions × Nat, ⋃ᵢ A : Ty WithST.ops (n+L.regions),
       ⋃ᵢ bound : PLift (L.regions ≤ cap),
      ⋃ᵢ _permitted : PLift (next ≤ L.name p.1 ∨ allowed (L.name p.1)),
      ⋃ᵢ _fresh : PLift (∀ i, L.address i ≠ p),
        let entry := Allocation.cell (L.name p.1) p.2 (renameTy (embedTypes n bound.down) A)
        [(xs,s,a,⟨L,U⟩)] ─── (entry :: xs,s,a,⟨addCell L p,snoc U A⟩)))

private def quantify {n : Nat} : ∀ d, Ty WithST.ops (n+d) → Ty WithST.ops n
  | 0, A => A
  | d+1, A => quantify d (all A)

/-- Reorder the variables of `∆,Σ,∆′` as `∆,∆′,Σ`. -/
private def reorder (n k d : Nat) : Fin (n+k+d) → Fin (n+d+k) :=
  Fin.addCases (Fin.addCases (fun i => (i.castAdd d).castAdd k) (Fin.natAdd (n+d)))
    (fun i => (Fin.natAdd n i).castAdd k)

open Instrumented (Eval Exec Fault addresses)

/-- Binding sites for names in a single derivation. Number fresh names in generation order.
Neither cell content types nor permission to extend existing regions constrain name selection. -/
structure Layout (D : Runtime.Scope) where
  scope : Runtime.Scope
  regions : D.regions ≤ scope.regions
  cells : 0+D.cells ≤ scope.cells
  aux : Nat

variable {D : Runtime.Scope} {n k d : Nat}

private def address (L : Runtime.Scope) (i : Fin L.cells) :=
  (L.name (L.address i).1,(L.address i).2)

def Layout.last (b : Layout D) (next : Nat) := next + (b.scope.regions - D.regions)

def Layout.fresh (b : Layout D) (next : Nat) (xs : List Address) : Prop :=
  let rs := List.range' next (b.scope.regions - D.regions)
  let ps := xs.reverse.filterMap fun | .cell r i => some (r,i) | _ => none
  (xs.reverse.filterMap fun | .region r => some r | _ => none) = rs ∧
  List.ofFn b.scope.name = List.ofFn D.name ++ rs ∧
  List.ofFn (address b.scope) = List.ofFn (address D) ++ ps ∧
  declared b.scope (b.last next)

def Layout.input (b : Layout D) (e : Body WithST.ops n 0 D) :
    Instrumented.Term b.scope (b.aux+n) :=
  rename (embedTypes (b.aux+n) b.regions ∘ reserve b.aux n D.regions) (Fin.castLE b.cells) e

/-- `d` counts type variables opened by ordinary evaluation. It is always 0 in ST execution. -/
structure Result (D : Runtime.Scope) (n d : Nat) extends Layout D where
  log : Instrumented.Log scope (aux+(n+d))
  term : Instrumented.Term scope (aux+(n+d))

structure Execution (D : Runtime.Scope) (n : Nat) extends Result D n 0 where
  heap : Instrumented.Heap scope (aux+n)

def Result.freshNames (o : Result D n d) (next : Nat) : Prop :=
  o.fresh next (addresses o.log) ∧
  (o.log.reverse.filterMap fun | .localType i => some i | _ => none) = List.range o.aux

def evaluates (next : Nat) (e : Body WithST.ops n 0 D) (o : Result D n d) : Prop :=
  o.freshNames next ∧ Eval o.scope (o.input e) o.log o.term

def executes (next r : Nat) (h : Fin k → Body WithST.ops n 0 D)
    (e : Body WithST.ops n 0 D) (o : Execution D n) : Prop :=
  o.freshNames next ∧ ∃ a, o.scope.name a = r ∧
    Exec o.scope a ⟨k,o.input ∘ h⟩ (o.input e) o.log o.heap o.term

def evalError (next : Nat) (e : Body WithST.ops n 0 D) : Prop :=
  ∃ b : Layout D, ∃ xs, b.fresh next xs ∧ Fault b.scope (.eval (b.input e)) xs

def execError (next r : Nat) (h : Fin k → Body WithST.ops n 0 D) (e : Body WithST.ops n 0 D) : Prop :=
  ∃ b : Layout D, ∃ xs a, b.fresh next xs ∧ b.scope.name a = r ∧
    Fault b.scope (.exec a ⟨k,b.input ∘ h⟩ (b.input e)) xs

/-- Theorem 6.3(1). Requantifying the type variables returned by each instrumented evaluation
recovers the original type. -/
def PureSafety : Prop :=
  ∀ (n next : Nat) (D : Runtime.Scope) (W : StoreTy WithST.ops n D)
    (e : Body WithST.ops n 0 D) (A : Ty WithST.ops (n+D.regions)),
    declared D next → boundary e → has (extendStore Fin.elim0 D W) e A →
    ¬ evalError next e ∧ ∀ d (o : Result D n d), evaluates next e o →
      let swap := reserve o.aux (n+d) D.regions ∘ reorder n D.regions d
      let W' : StoreTy WithST.ops (o.aux+(n+d)) D :=
        fun i => renameTy (fun j => swap (j.castAdd d)) (W i)
      let ρ := Fin.castLE (Nat.add_le_add_left o.regions (o.aux+(n+d)))
      ∃ (B : Ty WithST.ops (n+D.regions+d)) (U : StoreTy WithST.ops (o.aux+(n+d)) o.scope),
        A = quantify d B ∧
        Derives (extensions o.scope.regions (fun _ => False) next D W')
          (o.log,o.last next,o.aux,⟨o.scope,U⟩) ∧
        boundary (restore o.term) ∧
        has (extendStore Fin.elim0 o.scope U) (restore o.term) (renameTy (ρ ∘ swap) B)

/-- Theorem 6.3(2). Check each execution's returned store and result in the environment extended
with allocation-time types. -/
def ExecutionSafety : Prop :=
  ∀ (n next r k : Nat) (D : Runtime.Scope) (W : StoreTy WithST.ops n (D.active r k)),
    let L := D.active r k
    let Δ := extendStore (m := 0) Fin.elim0 L W
    ∀ (h : Fin k → Body WithST.ops n 0 L) (e : Body WithST.ops n 0 L)
      (A : Ty WithST.ops (n+L.regions)),
      declared L next → boundary e →
      has Δ e (st (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) A) →
      (∀ i, boundary (h i) ∧ has Δ (h i) (W (i.castAdd D.cells))) →
      ¬ execError next r h e ∧ ∀ o, executes next r h e o →
        let shift := reserve o.aux n L.regions
        let W' : StoreTy WithST.ops (o.aux+n) L := fun i => renameTy shift (W i)
        let ρ := Fin.castLE (Nat.add_le_add_left o.regions (o.aux+n)) ∘ shift
        ∃ U : StoreTy WithST.ops (o.aux+n) o.scope,
          Derives (extensions o.scope.regions (· = r) next L W')
            (o.log,o.last next,o.aux,⟨o.scope,U⟩) ∧
          let typed := fun (y : Instrumented.Term o.scope (o.aux+n)) B =>
            boundary (restore y) ∧ has (extendStore Fin.elim0 o.scope U) (restore y) B
          (∀ i, (address o.scope i).1 = r → (address o.scope i).2 < o.heap.1) ∧
          (∀ j, ∃ i, address o.scope i = (r,j.val) ∧ typed (o.heap.2 j) (U i)) ∧
          typed o.term (renameTy ρ A)

/-- Theorems 5.7 and 5.8 cited in §6.4. Erasing a successful derivation yields termination with
the same allocation sequence. Conversely, a finite erased evaluation corresponds to
instrumented evaluation with the same result or an instrumented error. -/
private def compatible {O : Type} (i : Mode) (start : Config i) (success : O → Prop)
    (observe : O → Config i × List Address) (failure : Prop) : Prop :=
  let terminal := fun z : Config i × List Address =>
    Derives (WithST.dyn.traces record i start []) z ∧ ¬ ∃ y, WithST.dyn.Step i z.1 y
  (∀ o, success o → terminal (observe o) ∧ WithST.dyn.Final i (observe o).1) ∧
  (∀ z, terminal z → failure ∨ ∃ o, success o ∧ observe o = z)

private def close {L : Runtime.Scope} (v : Instrumented.Term L n) : Expr :=
  resolve L (erase (restore v))

def PureCompatibility : Prop :=
  ∀ (n next : Nat) (D : Runtime.Scope) (e : Body WithST.ops n 0 D),
    declared D next → boundary e →
    compatible .eval (next,resolve D (erase e))
      (fun o : Σ d, Result D n d => evaluates next e o.2)
      (fun o => ((o.2.last next,close o.2.term),addresses o.2.log)) (evalError next e)

def ExecutionCompatibility : Prop :=
  ∀ (n next r k : Nat) (D : Runtime.Scope),
    let L := D.active r k
    let eraseIn := fun t : Body WithST.ops n 0 L => resolve L (erase t)
    ∀ (h : Fin k → Body WithST.ops n 0 L) (e : Body WithST.ops n 0 L),
      declared L next → boundary e → (∀ i, boundary (h i)) →
      compatible (.exec r) (next,⟨k,eraseIn ∘ h⟩,eraseIn e) (executes next r h e)
        (fun o => ((o.last next,⟨o.heap.1,close ∘ o.heap.2⟩,Erased.ret (close o.term)),addresses o.log))
        (execError next r h e)

/-- Corollary 6.4. After erasing a public term, no finite evaluation reaches `err`. -/
def ErasureSafety : Prop :=
  ∀ e A, Typed e A → ∀ z, WithST.dyn.Steps .eval (0,compile e) z →
    WithST.dyn.CanProgress .eval z

section
local notation "F" => (SystemF.ops ⊕ₛ WithST.ops)

/-- Pass annotated judgments of `rules` to the structural lemmas of System F. -/
abbrev typingParts : Parts :=
  ⟨WithST.ops, { Fragment.empty with rules := Fix.component.rules ⊕ᵢ primitives ⊕ᵢ runtime }⟩

theorem annotated_iff {j} :
    Derives WithST.staticRules (.annotated j) ↔ Derives typingParts.rules j := by
  constructor
  · intro h
    generalize eq : Erased.Judgment.annotated j = u at h
    induction h generalizing j with
    | apply s _ ih =>
      rcases s with (s | s) | (⟨_,_,e⟩ | ⟨_,s,e⟩ | ⟨_,_,_,_,⟨e⟩⟩ | ⟨_,_,_,_,_,_,_,_,_,⟨e⟩⟩)
      · cases s
      · cases s
      all_goals cases e; cases eq
      exact .apply s (fun i => ih i rfl)
  · intro h
    induction h with
    | apply s _ ih => exact .apply (.inr (.inr (.inl ⟨_,s,rfl⟩))) ih

private def under {a b} (l : Nat) (f : Fin a → Fin b) : Fin (a+l) → Fin (b+l) :=
  Fin.addCases (fun i => (f i).castAdd l) (Fin.natAdd b)

private theorem renTy_outer {p} (l : Nat) (f : Fin n → Fin p) (A : Ty WithST.ops n) :
    renameTy (under l f) (renameTy (Fin.castAdd l) A) =
      renameTy (Fin.castAdd l) (renameTy f A) := by
  rw [typingParts.rename_rename,typingParts.rename_rename]
  simp only [under,Fin.addCases_left]

private theorem renTy_closed {p} (f : Fin n → Fin p) (A : Ty WithST.ops 0) :
    renameTy f (renameTy Fin.elim0 A) = renameTy Fin.elim0 A := by
  rw [typingParts.rename_rename]
  exact congrArg (fun g => renameTy g A) (funext fun i => nomatch i)

theorem ren_st (f : Fin n → Fin k) (s A : Ty WithST.ops n) :
    renameTy f (st s A) = st (renameTy f s) (renameTy f A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.rename F (s := .ty)
    (γ := fun _ => n) (δ := fun _ => k) g _) (TwoLevel.lift_zero (fun _ => f))

theorem ren_stref (f : Fin n → Fin k) (s A : Ty WithST.ops n) :
    renameTy f (stref s A) = stref (renameTy f s) (renameTy f A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.rename F (s := .ty)
    (γ := fun _ => n) (δ := fun _ => k) g _) (TwoLevel.lift_zero (fun _ => f))

private theorem ren_store {m p q} {Γ : Env WithST.ops n m} {Ξ : Env WithST.ops p q}
    (f : Fin n → Fin p) (g : Fin m → Fin q) (ok : ∀ i, Ξ (g i) = renameTy f (Γ i))
    (D : Scope) (W : StoreTy WithST.ops n D) (i : Fin (m+D.cells)) :
    extendStore Ξ D (renameTy (under D.regions f) ∘ W) (under D.cells g i) =
      renameTy (under D.regions f) (extendStore Γ D W i) := by
  cases i using Fin.addCases with
  | left j => simp only [under,extendStore,Fin.addCases_left,ok]; exact (renTy_outer _ f _).symm
  | right j =>
    simp only [under,extendStore,Fin.addCases_right,ren_stref,Function.comp_apply]
    change stref (tvar _) _ = stref (tvar (under D.regions f (Fin.natAdd n (D.address j).1))) _
    simp only [under,Fin.addCases_right]

private theorem ren_fix {p} (f : Fin n → Fin p) :
    renameTy (E := WithST.ops) f Fix.scheme = Fix.scheme := by
  apply congrArg (Tree.node _)
  funext j
  let a := tvar (E := WithST.ops) (Fin.last n)
  change renameTy (under 1 f) (arr (arr a a) a) = _
  have last : renameTy (under 1 f) a = tvar (Fin.last p) := by
    change tvar (under 1 f (Fin.natAdd n (0 : Fin 1))) = _
    rw [under,Fin.addCases_right]; rfl
  rw [typingParts.rename_arr,typingParts.rename_arr,last]

theorem seq_typed {m} {Γ : Env WithST.ops n m} {x y A B}
    (tx : typingParts.Has Γ x A) (ty : typingParts.Has Γ y B) :
    typingParts.Has Γ (Runtime.seq x y) B := by
  refine .apply (.inr (.inr (.inr ⟨n,m,Γ,.inr (.inr (.inr ⟨x,y,A,B,⟨rfl⟩⟩))⟩))) ?_
  intro i; change Fin 2 at i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl | rfl
  · exact tx
  · exact ty

private theorem ren_cases : typingParts.Cases typingParts.Renaming := by
  rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,a,⟨rfl⟩⟩ | ⟨n,m,Γ,s⟩) _ ih
  · intro p q Ξ f g _
    have term : rename f g (Fix.fix (E := WithST.ops)) = Fix.fix := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [ren_fix,term]
    exact .apply (.inr (.inl ⟨p,q,Ξ,⟨rfl⟩⟩)) (fun j => nomatch j)
  · intro p q Ξ f g _
    change typingParts.Has Ξ _ (renameTy f (renameTy Fin.elim0 (scheme a)))
    have term : rename f g (ST.op (E := WithST.ops) a) = ST.op a := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [renTy_closed,term]
    exact .apply (.inr (.inr (.inl ⟨p,q,Ξ,a,⟨rfl⟩⟩))) (fun j => nomatch j)
  rcases s with eq | eq | ⟨D,A,(⟨W,e,eq⟩ | ⟨r,k,W,h,e,eq⟩)⟩ | ⟨x,y,A,B,eq⟩
  all_goals obtain ⟨rfl⟩ := eq
  all_goals intro p q Ξ f g ok
  · change typingParts.Has Ξ _ (renameTy f (renameTy Fin.elim0 (scheme .readSTRef)))
    have term : rename f g (Runtime.getST (E := WithST.ops)) = Runtime.getST := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [renTy_closed,term]
    exact .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inl ⟨rfl⟩⟩))) (fun j => nomatch j)
  · change typingParts.Has Ξ _ (renameTy f (renameTy Fin.elim0 setScheme))
    have term : rename f g (Runtime.setST (E := WithST.ops)) = Runtime.setST := by
      apply congrArg (Tree.node _); funext i; cases i
    rw [renTy_closed,term]
    exact .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inl ⟨rfl⟩)⟩))) (fun j => nomatch j)
  · let W' := renameTy (under D.regions f) ∘ W
    let e' := rename (under D.regions f) (under D.cells g) e
    refine .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inr (.inl
      ⟨D,renameTy f A,.inl ⟨W',e',⟨rfl⟩⟩⟩))⟩))) ?_
    intro i; change Fin 1 at i; rw [Subsingleton.elim i 0]
    have t := ih (0 : Fin 1) (extendStore Ξ D W') (under D.regions f) (under D.cells g) (ren_store f g ok D W)
    rw [renTy_outer] at t
    exact t
  · let L := D.active r k
    let W' := renameTy (under L.regions f) ∘ W
    let lift := rename (E := WithST.ops) (under L.regions f) (under L.cells g)
    have eq : rename f g (Runtime.run r k D h e) = Runtime.run r k D (lift ∘ h) (lift e) := by
      apply congrArg (Tree.node _); funext j; cases j <;> rfl
    change typingParts.Has Ξ (rename f g (Runtime.run r k D h e)) _
    rw [eq]
    refine .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inr (.inl
      ⟨D,renameTy f A,.inr ⟨r,k,W',lift ∘ h,lift e,⟨rfl⟩⟩⟩))⟩))) ?_
    intro i; change Option (Fin k) at i
    cases i with
    | some j => exact ih (some j) (extendStore Ξ L W') _ _ (ren_store f g ok L W)
    | none =>
      have t := ih none (extendStore Ξ L W') (under L.regions f) (under L.cells g) (ren_store f g ok L W)
      erw [ren_st,renTy_outer] at t
      have reg : renameTy (E := WithST.ops) (under L.regions f) (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) =
          tvar (Fin.natAdd p (0 : Fin (D.regions+1))) := by
        change tvar (under (D.regions+1) f (Fin.natAdd n (0 : Fin (D.regions+1)))) = _
        rw [under,Fin.addCases_right]
      erw [reg] at t
      exact t
  · have eq : rename f g (Runtime.seq x y) = Runtime.seq (rename f g x) (rename f g y) := by
      unfold rename Runtime.seq TwoLevel.rename
      erw [Signature.Action.run_node]
      apply congrArg (Tree.node _)
      funext i; cases i <;> erw [TwoLevel.lift_ren_term_zero] <;> rfl
    change typingParts.Has Ξ (rename f g (Runtime.seq x y)) _
    rw [eq]
    exact seq_typed (ih (0 : Fin 2) Ξ f g ok) (ih (1 : Fin 2) Ξ f g ok)

/-- §4.2. Renamings preserving variable lookup extend across type binders, term binders and local
stores. -/
theorem weaken {m p q} {Γ : Env WithST.ops n m} {Ξ : Env WithST.ops p q} {e A}
    (f : Fin n → Fin p) (g : Fin m → Fin q) (ok : ∀ i, Ξ (g i) = renameTy f (Γ i))
    (h : Derives WithST.staticRules (.annotated (.has Γ e A))) :
    Derives WithST.staticRules (.annotated (.has Ξ (rename f g e) (renameTy f A))) :=
  annotated_iff.mpr (typingParts.rename_has ren_cases (annotated_iff.mp h) Ξ f g ok)

theorem sub_st {p} (σ : Fin p → Ty WithST.ops n) (s A : Ty WithST.ops p) :
    substTy σ (st s A) = st (substTy σ s) (substTy σ A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.subst F (s := .ty)
    (γ := fun _ => p) (δ := fun _ => n) g _) (TwoLevel.up_zero F (fun _ => σ))

theorem sub_stref {p} (σ : Fin p → Ty WithST.ops n) (s A : Ty WithST.ops p) :
    substTy σ (stref s A) = stref (substTy σ s) (substTy σ A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.subst F (s := .ty)
    (γ := fun _ => p) (δ := fun _ => n) g _) (TwoLevel.up_zero F (fun _ => σ))

private theorem sub_closed {p} (σ : Fin n → Ty WithST.ops p) (A : Ty WithST.ops 0) :
    substTy σ (renameTy Fin.elim0 A) = renameTy Fin.elim0 A := by
  rw [typingParts.subst_rename]
  refine Eq.trans ?_ (typingParts.subst_id (renameTy Fin.elim0 A))
  rw [typingParts.subst_rename]
  exact congrArg (fun g => substTy g A) (funext fun i => nomatch i)

/-- Under local declarations, weaken incoming terms and leave bound regions and locations
unchanged. -/
def underTypes {p} (l : Nat) (σ : Fin n → Ty WithST.ops p) :
    Fin (n+l) → Ty WithST.ops (p+l) :=
  Fin.addCases (fun i => renameTy (Fin.castAdd l) (σ i)) (fun j => tvar (Fin.natAdd p j))

private def underStore {m p q} (D : Scope) (s : Fin m → Tm WithST.ops p q) :
    Fin (m+D.cells) → Body WithST.ops p q D :=
  Fin.addCases (fun i => rename (Fin.castAdd D.regions) (Fin.castAdd D.cells) (s i))
    (fun j => var (Fin.natAdd q j))

theorem sub_outer {p} (l : Nat) (σ : Fin n → Ty WithST.ops p) (A : Ty WithST.ops n) :
    substTy (underTypes l σ) (renameTy (Fin.castAdd l) A) =
      renameTy (Fin.castAdd l) (substTy σ A) := by
  rw [typingParts.subst_rename,typingParts.rename_subst]
  simp only [underTypes,Fin.addCases_left]

theorem sub_region {l p} (σ : Fin n → Ty WithST.ops p) (i : Fin l) :
    substTy (underTypes l σ) (tvar (Fin.natAdd n i)) = tvar (Fin.natAdd p i) := by
  change underTypes l σ (Fin.natAdd n i) = _
  rw [underTypes,Fin.addCases_right]

private theorem sub_store {m p q} {Γ : Env WithST.ops n m} {Ξ : Env WithST.ops p q}
    (σ : Fin n → Ty WithST.ops p) (s : Fin m → Tm WithST.ops p q)
    (ok : ∀ i, typingParts.Has Ξ (s i) (substTy σ (Γ i)))
    (D : Scope) (W : StoreTy WithST.ops n D) (i : Fin (m+D.cells)) :
    typingParts.Has (extendStore Ξ D (substTy (underTypes D.regions σ) ∘ W))
      (underStore D s i) (substTy (underTypes D.regions σ) (extendStore Γ D W i)) := by
  cases i using Fin.addCases with
  | left j =>
    simp only [underStore,extendStore,Fin.addCases_left,sub_outer]
    exact typingParts.rename_has ren_cases (ok j) _ (Fin.castAdd D.regions) (Fin.castAdd D.cells)
      (fun a => by rw [extendStore,Fin.addCases_left])
  | right j =>
    simp only [underStore,extendStore,Fin.addCases_right,sub_stref,sub_region]
    have t := typingParts.varTy (extendStore Ξ D (substTy (underTypes D.regions σ) ∘ W)) (Fin.natAdd q j)
    simp only [extendStore,Fin.addCases_right,Function.comp_apply] at t
    exact t

private theorem sub_cases : typingParts.Cases typingParts.Substitution := by
  rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,a,⟨rfl⟩⟩ | ⟨n,m,Γ,s⟩) _ ih
  · intro p q Ξ σ u _
    have term : subst σ u (Fix.fix (E := WithST.ops)) = Fix.fix := by
      apply congrArg (Tree.node _); funext i; cases i
    have eq := sub_closed σ Fix.scheme
    rw [ren_fix,ren_fix] at eq
    rw [term,eq]
    exact .apply (.inr (.inl ⟨p,q,Ξ,⟨rfl⟩⟩)) (fun j => nomatch j)
  · intro p q Ξ σ u _
    have term : subst σ u (ST.op (E := WithST.ops) a) = ST.op a := by
      apply congrArg (Tree.node _); funext i; cases i
    erw [term,sub_closed]
    exact .apply (.inr (.inr (.inl ⟨p,q,Ξ,a,⟨rfl⟩⟩))) (fun j => nomatch j)
  rcases s with eq | eq | ⟨D,A,(⟨W,e,eq⟩ | ⟨r,k,W,h,e,eq⟩)⟩ | ⟨x,y,A,B,eq⟩
  all_goals obtain ⟨rfl⟩ := eq
  all_goals intro p q Ξ σ u ok
  · have term : subst σ u (Runtime.getST (E := WithST.ops)) = Runtime.getST := by
      apply congrArg (Tree.node _); funext i; cases i
    erw [term,sub_closed]
    exact .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inl ⟨rfl⟩⟩))) (fun j => nomatch j)
  · have term : subst σ u (Runtime.setST (E := WithST.ops)) = Runtime.setST := by
      apply congrArg (Tree.node _); funext i; cases i
    erw [term,sub_closed]
    exact .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inl ⟨rfl⟩)⟩))) (fun j => nomatch j)
  · let W' := substTy (underTypes D.regions σ) ∘ W
    let e' := subst (underTypes D.regions σ) (underStore D u) e
    refine .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inr (.inl
      ⟨D,substTy σ A,.inl ⟨W',e',⟨rfl⟩⟩⟩))⟩))) ?_
    intro i; change Fin 1 at i; rw [Subsingleton.elim i 0]
    have t := ih (0 : Fin 1) (extendStore Ξ D W') (underTypes D.regions σ) (underStore D u) (sub_store σ u ok D W)
    erw [sub_outer] at t
    exact t
  · let L := D.active r k
    let W' := substTy (underTypes L.regions σ) ∘ W
    let lift := subst (underTypes L.regions σ) (underStore L u)
    have eq : subst σ u (Runtime.run r k D h e) = Runtime.run r k D (lift ∘ h) (lift e) := by
      apply congrArg (Tree.node _); funext j; cases j <;> rfl
    erw [eq]
    refine .apply (.inr (.inr (.inr ⟨p,q,Ξ,.inr (.inr (.inl
      ⟨D,substTy σ A,.inr ⟨r,k,W',lift ∘ h,lift e,⟨rfl⟩⟩⟩))⟩))) ?_
    intro i; change Option (Fin k) at i
    cases i with
    | some j => exact ih (some j) (extendStore Ξ L W') _ _ (sub_store σ u ok L W)
    | none =>
      have t := ih none (extendStore Ξ L W') (underTypes L.regions σ) (underStore L u) (sub_store σ u ok L W)
      erw [sub_st,sub_outer,sub_region] at t
      exact t
  · have eq : subst σ u (Runtime.seq x y) = Runtime.seq (subst σ u x) (subst σ u y) := by
      unfold subst Runtime.seq TwoLevel.subst
      erw [Signature.Action.run_node]
      apply congrArg (Tree.node _)
      funext i; cases i <;> erw [TwoLevel.lift_term_zero] <;> rfl
    erw [eq]
    exact seq_typed (ih (0 : Fin 2) Ξ σ u ok) (ih (1 : Fin 2) Ξ σ u ok)

/-- Simultaneous substitution from §4.2. Apply the same substitution to the body of `run` and all
cells. Also instantiate outer type variables in local declarations of `hide`. -/
theorem substitute {m p q} {Γ : Env WithST.ops n m} {Ξ : Env WithST.ops p q} {e A}
    (σ : Fin n → Ty WithST.ops p) (s : Fin m → Tm WithST.ops p q)
    (ok : ∀ i, Derives WithST.staticRules (.annotated (.has Ξ (s i) (substTy σ (Γ i)))))
    (h : Derives WithST.staticRules (.annotated (.has Γ e A))) :
    Derives WithST.staticRules (.annotated (.has Ξ (subst σ s e) (substTy σ A))) :=
  annotated_iff.mpr (typingParts.subst_has ren_cases sub_cases (annotated_iff.mp h)
    Ξ σ s (fun i => annotated_iff.mp (ok i)))

theorem primitive {m} (Γ : Env WithST.ops n m) (a : Prim) :
    typingParts.Has Γ (ST.op a) (substTy (fun i => tvar (Fin.elim0 i)) (scheme a)) := by
  rw [← typingParts.subst_rename Fin.elim0 tvar,typingParts.subst_id]
  exact .apply (.inr (.inr (.inl ⟨n,m,Γ,a,⟨rfl⟩⟩))) (fun j => nomatch j)

/-- Execution result `pure @ρ @A u` of §4.3. The stored term `u` need not be a value. -/
theorem ret_typed {m} {Γ : Env WithST.ops n m} {e A} (s : Ty WithST.ops n)
    (h : Derives WithST.staticRules (.annotated (.has Γ e A))) :
    Derives WithST.staticRules (.annotated (.has Γ (ST.ret s A e) (st s A))) := by
  have c := primitive Γ .pure
  rw [scheme] at c
  have f := typingParts.specialize (typingParts.specialize c s) A
  rw [typingParts.subst_arr,sub_st] at f
  exact annotated_iff.mpr (typingParts.appTy f (annotated_iff.mp h))

/-- Typing one layer of `K` from §4.2. -/
theorem bind_typed {m} {Γ : Env WithST.ops n m} {x f s A B}
    (t : Derives WithST.staticRules (.annotated (.has Γ x (st s A))))
    (u : Derives WithST.staticRules (.annotated (.has Γ f (arr A (st s B))))) :
    Derives WithST.staticRules (.annotated (.has Γ (ST.bindM s A B x f) (st s B))) := by
  have c := primitive Γ .bind
  rw [scheme] at c
  have b := typingParts.specialize (typingParts.specialize (typingParts.specialize c s) A) B
  simp only [typingParts.subst_arr,sub_st] at b
  exact annotated_iff.mpr (typingParts.appTy (typingParts.appTy b (annotated_iff.mp t)) (annotated_iff.mp u))

variable {m r : Nat} (Γ : Env WithST.ops n m) (W : StoreTy WithST.ops n (D.active r k))

/-- `system-f-fix-st.md` §§4.1 and 4.4 (lines 325–327). Check current-region references in order:
outer variables, allocated cells, retired declarations. Equality of state types determines the
bound region without relying on address checks in erased read and write rules. -/
theorem active_address (i : Fin (m+(D.active r k).cells))
    (A : Ty WithST.ops (n+(D.regions+1)))
    (h : extendStore Γ (D.active r k) W i =
      stref (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) A) :
    ∃ j : Fin k, resolve (m := m) (D.active r k) (Untyped.var i) = loc r j.val ∧
      W (j.castAdd D.cells) = A := by
  cases i using Fin.addCases with
  | left i =>
    simp only [extendStore,Fin.addCases_left] at h
    generalize Γ i = B at h
    cases B with
    | node a c =>
      rcases a with a | a
      · cases h
      have tag := (Tree.node.inj h).1
      cases Sum.inr.inj tag
      have e := congrFun (eq_of_heq (Tree.node.inj h).2) true
      generalize c true = C at e
      cases C with
      | node b d =>
        rcases b with ⟨_,j⟩ | b
        · have eq := congrArg (fun x => x.2.val) (Sum.inl.inj (Tree.node.inj e).1)
          change (liftRen (Γ := fun _ : Unit => n) (Δ := fun _ => n+(D.regions+1))
            (fun _ => Fin.castAdd (D.regions+1)) (fun _ => 0) () j).val = n + 0 at eq
          rw [TwoLevel.lift_zero] at eq
          exact False.elim (Nat.ne_of_lt (show j.val < n from j.isLt) eq)
        · cases e
  | right i =>
    simp only [extendStore,Fin.addCases_right] at h
    have reg := congrFun (eq_of_heq (Tree.node.inj h).2) true
    have ty := congrFun (eq_of_heq (Tree.node.inj h).2) false
    have eq := congrArg (fun x => x.2.val) (Sum.inl.inj (Tree.node.inj reg).1)
    change n + ((D.active r k).address i).1.val = n + 0 at eq
    cases i using Fin.addCases with
    | left j =>
      refine ⟨j,?_,ty⟩
      change Fin.addCases (motive := fun _ => Term m) Untyped.var
        (fun a => loc ((D.active r k).name ((D.active r k).address a).1)
          ((D.active r k).address a).2) (Fin.natAdd m (j.castAdd D.cells)) = _
      simp only [Fin.addCases_right,Scope.active,Fin.addCases_left,Fin.cases_zero]
    | right j =>
      simp only [Scope.active,Fin.addCases_right,Fin.val_succ] at eq
      omega

private theorem inversion : typingParts.Inversion := by
  rintro _ (⟨_,_,_,⟨rfl⟩⟩ | ⟨_,_,_,_,⟨rfl⟩⟩ | ⟨_,_,_,s⟩) _ _
  · exact .inl trivial
  · exact .inl trivial
  rcases s with eq | eq | ⟨_,_,(⟨_,_,eq⟩ | ⟨_,_,_,_,_,eq⟩)⟩ | ⟨_,_,_,_,eq⟩
  all_goals obtain ⟨rfl⟩ := eq; exact .inl trivial

private theorem var_type {Γ : Env WithST.ops n m} {i A}
    (h : has Γ (var i) A) : Γ i = A := by
  obtain ⟨⟨r,eq⟩,_⟩ := IC.invert (foreign := typingParts.Foreign) inversion (annotated_iff.mp h) (fun z => z)
  cases r <;> obtain ⟨e⟩ := eq <;> cases e
  rfl

/-- In §4.1, `dom(H) = dom(Tρ)` is the `Fin k` shared in `storePremises`. A read in §4.3 extracts
the derivation at that index; a write replaces just that derivation. -/
theorem active_cell (i : Fin (m+(D.active r k).cells))
    (A : Ty WithST.ops (n+(D.regions+1)))
    (ref : Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W)
      (var i) (stref (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) A))))
    (h : Fin k → Body WithST.ops n m (D.active r k))
    (heap : ∀ j, Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W)
      (h j) (W (j.castAdd D.cells))))) :
    ∃ j : Fin k, resolve (m := m) (D.active r k) (Untyped.var i) = loc r j.val ∧
      W (j.castAdd D.cells) = A ∧
      Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W) (h j) A)) := by
  obtain ⟨j,addr,ty⟩ := active_address Γ W i A (var_type ref)
  exact ⟨j,addr,ty,ty ▸ heap j⟩

theorem subst_app {a b} (σ : Fin a → Term b) (f x : Term a) :
    Untyped.subst σ (Untyped.app f x) =
      Untyped.app (Untyped.subst σ f) (Untyped.subst σ x) := by
  unfold Untyped.subst Untyped.app TwoLevel.subst
  erw [Signature.Action.run_node]
  apply congrArg (Tree.node _)
  funext i
  cases i <;> erw [TwoLevel.lift_term_zero] <;> rfl

variable (next : Nat) (δ : Fin m → Expr)

/-- §4.3, term β. `δ` resolves outer references. Argument `x` need not be a value. -/
theorem beta {A B : Ty WithST.ops n} {b : Tm WithST.ops n (m+1)} {x}
    (tb : Derives WithST.staticRules (.annotated (.has (snoc Γ A) b B)))
    (tx : Derives WithST.staticRules (.annotated (.has Γ x A))) :
    WithST.dyn.Step .eval (next,Untyped.subst δ (erase (app (lam A b) x)))
      (next,Untyped.subst δ (erase (subst tvar (snoc var x) b))) ∧
    Derives WithST.staticRules (.annotated (.has Γ (subst tvar (snoc var x) b) B)) := by
  constructor
  · have args : erase ∘ snoc (var (E := WithST.ops)) x = snoc Untyped.var (erase x) := by
      funext i
      cases i using Fin.lastCases <;> simp only [Function.comp_apply,snoc_castSucc,snoc_last] <;> rfl
    change WithST.dyn.Step .eval (next,Untyped.subst δ (Untyped.app (Untyped.lam (erase b)) (erase x))) _
    rw [subst_app,Untyped.subst_lam,erase_subst,args,← Untyped.close_beta]
    exact .root (.inl (.embed (i := ()) (.inl
      (.beta next (Untyped.subst (Untyped.liftSub 1 δ) (erase b)) (Untyped.subst δ (erase x))))))
  · exact annotated_iff.mpr (typingParts.subst_last ren_cases sub_cases
      (annotated_iff.mp tb) (annotated_iff.mp tx))

/-- §4.3, type β. Type abstraction and application disappear, leaving identical erased terms. -/
theorem type_beta (A : Ty WithST.ops n) {b : Tm WithST.ops (n+1) m} {C}
    (tb : Derives WithST.staticRules (.annotated (.has (fun i => renameTy Fin.castSucc (Γ i)) b C))) :
    erase (tapp (tabs b) A) = erase (subst (snoc tvar A) var b) ∧
    Derives WithST.staticRules (.annotated (.has Γ (subst (snoc tvar A) var b) (substTy (snoc tvar A) C))) := by
  exact ⟨(erase_subst_types _ b).symm,annotated_iff.mpr
    (typingParts.inst_body ren_cases sub_cases (Γ := Γ) (annotated_iff.mp tb) A)⟩

theorem beta_preservation {A B b x}
    (t : Derives WithST.staticRules (.annotated (.has Γ (app (lam A b) x) B))) :
    WithST.dyn.Step .eval (next,Untyped.subst δ (erase (app (lam A b) x)))
      (next,Untyped.subst δ (erase (subst tvar (snoc var x) b))) ∧
    Derives WithST.staticRules (.annotated (.has Γ (subst tvar (snoc var x) b) B)) := by
  obtain ⟨tb,tx⟩ := typingParts.beta_inv inversion (annotated_iff.mp t)
  exact beta Γ next δ (annotated_iff.mpr tb) (annotated_iff.mpr tx)

theorem type_beta_preservation {A B b}
    (t : Derives WithST.staticRules (.annotated (.has Γ (tapp (tabs b) A) B))) :
    erase (tapp (tabs b) A) = erase (subst (snoc tvar A) var b) ∧
    Derives WithST.staticRules (.annotated (.has Γ (subst (snoc tvar A) var b) B)) := by
  obtain ⟨_,rfl,tb⟩ := typingParts.typeBeta_inv inversion (annotated_iff.mp t)
  exact type_beta Γ A (annotated_iff.mpr tb)

/-- §4.3. Unfolding `fix @A f` does not demand evaluation of `f`. -/
theorem unfold_fix (A : Ty WithST.ops n) (f : Tm WithST.ops n m)
    (t : Derives WithST.staticRules (.annotated (.has Γ f (arr A A)))) :
    let x := app (tapp Fix.fix A) f
    WithST.dyn.Step .eval (next,Untyped.subst δ (erase x))
      (next,Untyped.subst δ (erase (app f x))) ∧
      Derives WithST.staticRules (.annotated (.has Γ (app f x) A)) := by
  intro x
  constructor
  · change WithST.dyn.Step .eval
      (next,Untyped.subst δ (Untyped.app Fix.erased (erase f)))
      (next,Untyped.subst δ (Untyped.app (erase f) (Untyped.app Fix.erased (erase f))))
    have eq : Untyped.subst δ Fix.erased = Fix.erased := by
      apply congrArg (Tree.node _); funext i; cases i
    simp only [subst_app,eq]
    exact .root (.inl (.embed (i := ()) (.inr (.unfoldFix next (Untyped.subst δ (erase f))))))
  · have c : typingParts.Has Γ Fix.fix Fix.scheme :=
      .apply (.inr (.inl ⟨n,m,Γ,⟨rfl⟩⟩)) (fun j => nomatch j)
    unfold Fix.scheme at c
    have u := typingParts.tappTy c A
    unfold Parts.inst at u
    rw [typingParts.subst_arr,typingParts.subst_arr] at u
    have eq : substTy (snoc tvar A) (tvar (Fin.last n)) = A := snoc_last tvar A
    rw [eq] at u
    have tf := annotated_iff.mp t
    exact annotated_iff.mpr (typingParts.appTy tf (typingParts.appTy u tf))

local notation "L" => (D.active r k)
local notation "ρ" => (tvar (E := WithST.ops) (Fin.natAdd n (0 : Fin (D.regions+1))))
local notation "Δ" => (extendStore Γ L W)
local notation "out" => (fun t : Body WithST.ops n m L => Untyped.subst δ (resolve L (erase t)))

private theorem resolve_app (f x : Body WithST.ops n m L) :
    out (app f x) = Untyped.app (out f) (out x) := by
  change Untyped.subst δ (resolve L (Untyped.app (erase f) (erase x))) = _
  unfold resolve
  rw [subst_app,subst_app]

private theorem resolve_ret (s A : Ty WithST.ops (n+(L).regions)) (x : Body WithST.ops n m L) :
    out (ST.ret s A x) = Erased.ret (out x) := by
  refine (resolve_app δ (op2 .pure s A) x).trans ?_
  apply congrArg (fun f => Untyped.app f (out x))
  apply congrArg (Tree.node _); funext a; cases a

variable (i : Fin (m+(D.active r k).cells)) (A : Ty WithST.ops (n+(D.regions+1)))
    (ref : Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W)
      (var i) (stref (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) A))))
    (h : Fin k → Body WithST.ops n m (D.active r k))
    (heap : ∀ j, Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W)
      (h j) (W (j.castAdd D.cells)))))

/-- §4.2, region exit; §4.3, `RunReturn`. Binding local declarations with `hide` preserves typing
of locations captured by `u` and the erasure even after discarding the heap. -/
theorem run_return (B : Ty WithST.ops n) (u : Body WithST.ops n m L)
    (t : Derives WithST.staticRules (.annotated (.has Δ u (renameTy (Fin.castAdd (L).regions) B)))) :
    WithST.dyn.Step .eval
      (next,Erased.run r ⟨k,out ∘ h⟩ (out (ST.ret ρ (renameTy (Fin.castAdd (L).regions) B) u)))
      (next,Untyped.subst δ (erase (hide L u))) ∧
    Derives WithST.staticRules (.annotated (.has Γ (hide L u) B)) := by
  constructor
  · erw [resolve_ret (D := D) (r := r) (k := k) δ ρ _ u]
    exact .root (.inr (.exit next r ⟨k,out ∘ h⟩ (out u)))
  · refine .apply (.inr (.inr (.inl ⟨_,.inr (.inr (.inr
      ⟨n,m,Γ,.inr (.inr (.inl ⟨L,B,.inl ⟨W,u,⟨rfl⟩⟩⟩))⟩)),rfl⟩))) ?_
    intro j; change Fin 1 at j; rw [Subsingleton.elim j 0]; exact t

theorem resolve_run (e : Body WithST.ops n m L) :
    Untyped.subst δ (erase (Runtime.run r k D h e)) = Erased.run r ⟨k,out ∘ h⟩ (out e) := by
  unfold Untyped.subst
  change TwoLevel.subst _ _ (Erased.run r ⟨k,fun i => resolve L (erase (h i))⟩ (resolve L (erase e))) = _
  unfold Erased.run TwoLevel.subst
  erw [Signature.Action.run_node]
  apply congrArg (Tree.node _); funext j
  cases j <;> erw [TwoLevel.lift_term_zero] <;> rfl

private theorem run_typed (B : Ty WithST.ops n) (e : Body WithST.ops n m L)
    (ps : ∀ p, Derives WithST.staticRules (.annotated
      ((storePremises Γ r k D W h e (renameTy (Fin.castAdd (L).regions) B)).2 p))) :
    has Γ (Runtime.run r k D h e) B :=
  .apply (.inr (.inr (.inl ⟨_,.inr (.inr (.inr
    ⟨n,m,Γ,.inr (.inr (.inl ⟨D,B,.inr ⟨r,k,W,h,e,⟨rfl⟩⟩⟩))⟩)),rfl⟩))) ps

/-- §4.3, `RunStart`. Instantiate the type abstraction's bound variable with a fresh state type.
Weakening the outer result type `B` by one keeps the fresh state type out of `B`. -/
theorem run_start (B : Ty WithST.ops n) (p : Tm WithST.ops n m)
    (t : Derives WithST.staticRules (.annotated (.has Γ p
      (all (st (tvar (Fin.last n)) (renameTy Fin.castSucc B)))))) :
    let D₀ : Scope := ⟨0,Fin.elim0,0,Fin.elim0⟩
    let e := tapp (rename Fin.castSucc id p) (tvar (Fin.last n))
    let y := Runtime.run (n := n) (m := m) next 0 D₀ Fin.elim0 e
    WithST.dyn.Step .eval (next,Untyped.subst δ (erase (ST.runST B p)))
      (next+1,Untyped.subst δ (erase y)) ∧
      Derives WithST.staticRules (.annotated (.has Γ y B)) := by
  intro D₀ e y
  let S := D₀.active next 0
  let Ξ := extendStore Γ S (W := Fin.elim0)
  have lookup (j : Fin m) : Ξ j = renameTy Fin.castSucc (Γ j) := by
    unfold Ξ extendStore
    erw [TwoLevel.addCases_zero]; rfl
  constructor
  · have eq : Untyped.subst δ (erase y) =
        Erased.run next ⟨0,Fin.elim0⟩ (Untyped.subst δ (erase p)) := by
      refine (resolve_run (r := next) (D := D₀) (k := 0) δ Fin.elim0 e).trans ?_
      congr 1
      · apply congrArg (Sigma.mk 0); funext j; exact Fin.elim0 j
      · change Untyped.subst δ (resolve S (erase (rename Fin.castSucc id p))) = _
        erw [erase_rename]
        unfold resolve
        erw [TwoLevel.addCases_zero]
        erw [Untyped.subst_rename]
        exact congrArg (Untyped.subst δ) (TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (erase p))
    rw [eq]
    change WithST.dyn.Step .eval (next,Untyped.subst δ (Untyped.app (Erased.op .runST) (erase p))) _
    have opEq : Untyped.subst δ (Erased.op .runST) = Erased.op .runST := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [subst_app,opEq]
    exact .root (.inr (.enter next (Untyped.subst δ (erase p))))
  · refine run_typed (D := D₀) (r := next) (k := 0) Γ Fin.elim0 Fin.elim0 B e ?_
    intro j; change Option (Fin 0) at j
    cases j with
    | some j => exact Fin.elim0 j
    | none =>
      let C := st (tvar (Fin.last n)) (renameTy Fin.castSucc B)
      have u := weaken (Ξ := Ξ) Fin.castSucc id lookup t
      have inst := typingParts.tappTy (C := renameTy (under 1 Fin.castSucc) C)
        (annotated_iff.mp u) (tvar (Fin.last n))
      have same : (fun i => snoc (tvar (E := WithST.ops)) (tvar (Fin.last n))
          (under 1 Fin.castSucc i)) = tvar := by
        funext i
        cases i using Fin.lastCases with
        | last => simp only [under,addCases_one,snoc_last]; exact snoc_last tvar _
        | cast i => simp only [under,addCases_one,snoc_castSucc]; exact snoc_castSucc tvar _ _
      unfold Parts.inst at inst
      rw [typingParts.subst_rename,same,typingParts.subst_id] at inst
      exact annotated_iff.mpr inst

/-- §4.2, context reconstruction; §4.3, `RunStep`. Use the inner store type after execution and
restore the original outer `Γ` and `B`. The inner cell count need not stay fixed. -/
theorem run_step {s : Nat} {H : Heap 0} {a : Expr} (B : Ty WithST.ops n)
    (e : Body WithST.ops n m L)
    (step : WithST.dyn.Step (.exec r) (s,H,a) (next,⟨k,out ∘ h⟩,out e))
    (ps : ∀ p, Derives WithST.staticRules (.annotated
      ((storePremises Γ r k D W h e (renameTy (Fin.castAdd (L).regions) B)).2 p))) :
    WithST.dyn.Step .eval (s,Erased.run r H a)
      (next,Untyped.subst δ (erase (Runtime.run r k D h e))) ∧
    Derives WithST.staticRules (.annotated (.has Γ (Runtime.run r k D h e) B)) := by
  constructor
  · rw [resolve_run]
    exact .under (D := WithST.dyn) (i := .exec r) (c := (s,H,a))
      (d := (next,⟨k,out ∘ h⟩,out e)) (.inr (.underRun r)) step
  · exact run_typed Γ W h B e ps

/-- Reconstruct `K` in §4.2. `f` is the continuation weakened to the post-execution environment.
The original heap `H` and final heap may differ in size. -/
theorem bind_step {s : Nat} {H : Heap 0} {a : Expr}
    (B : Ty WithST.ops (n+(L).regions)) (e f : Body WithST.ops n m L)
    (tf : Derives WithST.staticRules (.annotated (.has Δ f (arr A (st ρ B)))))
    (step : WithST.dyn.Step (.exec r) (s,H,a) (next,⟨k,out ∘ h⟩,out e))
    (ps : ∀ p, Derives WithST.staticRules (.annotated ((storePremises Γ r k D W h e A).2 p))) :
    WithST.dyn.Step (.exec r) (s,H,Erased.bindM a (out f))
      (next,⟨k,out ∘ h⟩,out (ST.bindM ρ A B e f)) ∧
    ∀ p, Derives WithST.staticRules (.annotated
      ((storePremises Γ r k D W h (ST.bindM ρ A B e f) B).2 p)) := by
  constructor
  · have eq : out (ST.bindM ρ A B e f) = Erased.bindM (out e) (out f) := by
      unfold ST.bindM
      erw [resolve_app δ _ f,resolve_app δ _ e]
      congr 2
      apply congrArg (Tree.node _); funext j; cases j
    erw [eq]
    exact .under (D := WithST.dyn) (i := .exec r) (c := (s,H,a))
      (d := (next,⟨k,out ∘ h⟩,out e)) (.inr (.underBind r (out f))) step
  intro p; change Option (Fin k) at p
  cases p with
  | none => exact bind_typed (ps none) tf
  | some j => exact ps (some j)

include heap in
/-- §4.3, `bind (pure u) f`. Apply the continuation to `u` and reuse every cell derivation
unchanged. -/
theorem bind_pure (B : Ty WithST.ops (n+(L).regions)) (u f : Body WithST.ops n m L)
    (tu : Derives WithST.staticRules (.annotated (.has Δ u A)))
    (tf : Derives WithST.staticRules (.annotated (.has Δ f (arr A (st ρ B))))) :
    WithST.dyn.Step (.exec r) (next,⟨k,out ∘ h⟩,Erased.bindM (out (ST.ret ρ A u)) (out f))
      (next,⟨k,out ∘ h⟩,out (app f u)) ∧
    ∀ p, Derives WithST.staticRules (.annotated ((storePremises Γ r k D W h (app f u) B).2 p)) := by
  constructor
  · erw [resolve_ret (D := D) (r := r) (k := k) δ ρ A u,resolve_app δ f u]
    exact .root (.inr (.bindPure next r ⟨k,out ∘ h⟩ (out u) (out f)))
  intro p; change Option (Fin k) at p
  cases p with
  | some a => exact heap a
  | none => exact annotated_iff.mpr (typingParts.appTy (annotated_iff.mp tf) (annotated_iff.mp tu))

theorem subst_loc {a b t j} (σ : Fin a → Term b) :
    Untyped.subst σ (loc t j) = loc t j := by
  apply congrArg (Tree.node _); funext i; cases i

local notation "L₁" => (D.active r (k+1))
local notation "out₁" => (fun t : Body WithST.ops n m L₁ => Untyped.subst δ (resolve L₁ (erase t)))

include heap in
/-- §4.3 (lines 289–291). `k` is the first address outside the current heap. Insert the content
type and term at the same position in `W` and `h`. Only retired declaration indices shift by
one. The last conclusion is weakening from §4.2 for any side term, including the continuation
of `bind`. -/
theorem newRef_step (x : Body WithST.ops n m L)
    (t : Derives WithST.staticRules (.annotated (.has Δ x A))) :
    let W' := Fin.addCases (motive := fun _ => Ty WithST.ops (n+(D.regions+1)))
      (snoc (fun j : Fin k => W (j.castAdd D.cells)) A) (fun j => W (Fin.natAdd k j))
    let i := Fin.natAdd m ((Fin.last k).castAdd D.cells)
    ∃ h' : Fin (k+1) → Body WithST.ops n m L₁,
      out₁ (var i) = loc r k ∧
      WithST.dyn.Step (.exec r) (next,⟨k,out ∘ h⟩,Erased.newSTRef (out x))
        (next,⟨k+1,out₁ ∘ h'⟩,out₁ (ST.ret ρ (stref ρ A) (var i))) ∧
      (∀ p, Derives WithST.staticRules (.annotated
        ((storePremises Γ r (k+1) D W' h' (ST.ret ρ (stref ρ A) (var i)) (stref ρ A)).2 p))) ∧
      ∀ e B, Derives WithST.staticRules (.annotated (.has Δ e B)) →
        ∃ e', Derives WithST.staticRules (.annotated (.has (extendStore Γ L₁ W') e' B)) ∧
          out₁ e' = out e := by
  intro W' i
  have old (j : Fin k) : W' (j.castSucc.castAdd D.cells) = W (j.castAdd D.cells) := by
    unfold W'; erw [Fin.addCases_left,snoc_castSucc]
  have new : W' ((Fin.last k).castAdd D.cells) = A := by
    unfold W'; erw [Fin.addCases_left,snoc_last]
  have closed (j : Fin D.cells) : W' (Fin.natAdd (k+1) j) = W (Fin.natAdd k j) := by
    unfold W'; erw [Fin.addCases_right]
  let g : Fin (m+(L).cells) → Fin (m+(L₁).cells) :=
    Fin.addCases (Fin.castAdd (L₁).cells)
      (fun j => Fin.natAdd m (under D.cells Fin.castSucc j))
  let lift : Body WithST.ops n m L → Body WithST.ops n m L₁ := rename id g
  have lookup (a) : extendStore Γ L₁ W' (g a) = Δ a := by
    cases a using Fin.addCases with
    | left a => simp only [g,extendStore,Fin.addCases_left]; rfl
    | right a =>
      cases a using Fin.addCases <;>
        simp only [g,extendStore,Scope.active,under,Fin.addCases_left,Fin.addCases_right,old,closed]
  have keep {e B} (d : has Δ e B) : has (extendStore Γ L₁ W') (lift e) B := by
    have u := weaken (Ξ := extendStore Γ L₁ W') id g
      (fun a => (lookup a).trans (TwoLevel.rename_id F (Δ a)).symm) d
    exact (show renameTy id B = B from TwoLevel.rename_id F B) ▸ u
  have same (e : Body WithST.ops n m L) : out₁ (lift e) = out e := by
    change Untyped.subst δ (resolve L₁ (erase (rename id g e))) = Untyped.subst δ (resolve L (erase e))
    erw [erase_rename id g e]
    unfold resolve
    rw [Untyped.subst_rename]
    apply congrArg (Untyped.subst δ)
    apply congrArg (fun σ => Untyped.subst (k := m) σ (erase e))
    funext a
    cases a using Fin.addCases with
    | left a => simp only [g,Function.comp_apply,Fin.addCases_left]
    | right a =>
      cases a using Fin.addCases <;>
        simp only [g,Function.comp_apply,Scope.active,under,Fin.addCases_left,Fin.addCases_right,Fin.val_castSucc]
  have addr : out₁ (var i) = loc r k := by
    change Untyped.subst δ (Fin.addCases (motive := fun _ => Term m) Untyped.var
      (fun a => loc ((L₁).name ((L₁).address a).1) ((L₁).address a).2) i) = _
    simp only [i,Scope.active,Fin.addCases_right,Fin.addCases_left,Fin.cases_zero,subst_loc,Fin.val_last]
  let h' : Fin (k+1) → Body WithST.ops n m L₁ := snoc (lift ∘ h) (lift x)
  refine ⟨h',addr,?_,?_,fun e _ d => ⟨lift e,keep d,same e⟩⟩
  · have contents : out₁ ∘ h' = snoc (out ∘ h) (out x) := by
      funext j
      cases j using Fin.lastCases <;>
        simp only [Function.comp_apply,h',snoc_castSucc,snoc_last,same]
    erw [resolve_ret (D := D) (r := r) (k := k+1) δ ρ (stref ρ A) (var i),addr,contents]
    exact .root (.inr (.newRef next r ⟨k,out ∘ h⟩ (out x)))
  · intro p; change Option (Fin (k+1)) at p
    cases p with
    | none =>
      have fresh : extendStore Γ L₁ W' i = stref ρ A := by
        simp only [i,extendStore,Scope.active,Fin.addCases_right,Fin.addCases_left,new]
      apply ret_typed
      erw [← fresh]
      exact annotated_iff.mpr (typingParts.varTy _ i)
    | some j =>
      change has (extendStore Γ L₁ W') (h' j) (W' (j.castAdd D.cells))
      cases j using Fin.lastCases with
      | last => simp only [h',new,snoc_last]; exact keep t
      | cast j => simp only [h',old,snoc_castSucc]; exact keep (heap j)

include ref heap in
/-- §4.3, read. Apply `get` with the address witness of §4.4 and reconstruct all premises required
by `run` for the same heap and `pure (H(ℓ))`. -/
theorem get_step :
    ∃ j : Fin k, out (var i) = loc r j.val ∧
      Derives WithST.staticRules (.annotated (.has Δ (h j) A)) ∧
      WithST.dyn.Step (.exec r) (next,⟨k,out ∘ h⟩,getRef (out (var i)))
        (next,⟨k,out ∘ h⟩,out (ST.ret ρ A (h j))) ∧
      ∀ p, Derives WithST.staticRules (.annotated
        ((storePremises Γ r k D W h (ST.ret ρ A (h j)) A).2 p)) := by
  obtain ⟨j,eq,_,t⟩ := active_cell Γ W i A ref h heap
  have addr : out (var i) = loc r j.val := by
    change Untyped.subst δ (resolve L (Untyped.var i)) = _
    rw [eq,subst_loc]
  refine ⟨j,addr,t,?_,?_⟩
  · erw [addr,resolve_ret (D := D) (r := r) (k := k) δ ρ A (h j)]
    exact .root (.inr (.get next r ⟨k,out ∘ h⟩ j r))
  · intro p; change Option (Fin k) at p
    cases p with
    | none => exact ret_typed ρ t
    | some a => exact heap a

include ref heap in
/-- §4.3, write. `setST` returns the reference. Replace only the term at that address and check
all cells and the result term under the same `W`. -/
theorem set_step (x : Body WithST.ops n m L)
    (t : Derives WithST.staticRules (.annotated (.has Δ x A))) :
    ∃ j : Fin k, out (var i) = loc r j.val ∧
      let h' := fun a => if a = j then x else h a
      WithST.dyn.Step (.exec r) (next,⟨k,out ∘ h⟩,setRef (out (var i)) (out x))
        (next,⟨k,out ∘ h'⟩,out (ST.ret ρ (stref ρ A) (var i))) ∧
      ∀ p, Derives WithST.staticRules (.annotated
        ((storePremises Γ r k D W h' (ST.ret ρ (stref ρ A) (var i)) (stref ρ A)).2 p)) := by
  obtain ⟨j,eq,ty,_⟩ := active_cell Γ W i A ref h heap
  have addr : out (var i) = loc r j.val := by
    change Untyped.subst δ (resolve L (Untyped.var i)) = _
    rw [eq,subst_loc]
  refine ⟨j,addr,?_,?_⟩
  · have update : out ∘ (fun a => if a = j then x else h a) =
        fun a => if a = j then out x else (out ∘ h) a := by
      funext a; simp only [Function.comp_apply]; split <;> rfl
    rw [resolve_ret,addr,update]
    exact .root (.inr (.set next r ⟨k,out ∘ h⟩ j r (out x)))
  · intro p; change Option (Fin k) at p
    cases p with
    | none => exact ret_typed ρ ref
    | some a =>
      change has Δ (if a = j then x else h a) (W (a.castAdd D.cells))
      split
      · subst a; rw [ty]; exact t
      · exact heap a

end

section
variable {m : Nat} {Γ : Env WithST.ops n m} (next : Nat) (δ : Fin m → Expr)
local notation "close[" e "]" => Untyped.subst δ (erase e)

theorem erase_app {n m} (f x : Tm WithST.ops n m) :
    erase (app f x) = Untyped.app (erase f) (erase x) := rfl

theorem erase_tapp {n m} (f : Tm WithST.ops n m) (A) : erase (tapp f A) = erase f := rfl

theorem erase_op {n m} (p : Prim) :
    erase (ST.op (E := WithST.ops) (n := n) (m := m) p) = Erased.op p := rfl

private theorem erase_lam {n m} (A) (b : Tm WithST.ops n (m+1)) :
    erase (lam A b) = Untyped.lam (erase b) := rfl

theorem subst_op {a b} (σ : Fin a → Term b) (p : Prim) :
    Untyped.subst σ (Erased.op p) = Erased.op p := by
  apply congrArg (Tree.node _); funext j; cases j

theorem sub_unit {p} (σ : Fin p → Ty WithST.ops n) : substTy σ unitTy = unitTy := by
  apply congrArg (Tree.node _); funext j; cases j

/-- Case analysis inspects only the erased scrutinee and returns the selected branch unevaluated. -/
theorem unit_case {e x : Tm WithST.ops n m} {A}
    (v : close[e] = Erased.op .unitVal)
    (t : Derives WithST.staticRules (.annotated (.has Γ x A))) :
    WithST.dyn.Step .eval (next,close[ST.caseUnit A e x]) (next,close[x]) ∧
      Derives WithST.staticRules (.annotated (.has Γ x A)) := by
  simp only [ST.caseUnit,erase_app,erase_tapp,erase_op,subst_app,subst_op,v]
  exact ⟨.root (.inr (.unitCase next close[x])),t⟩

theorem bool_case {e x y : Tm WithST.ops n m} {A b}
    (v : close[e] = Erased.op (.boolVal b))
    (tx : Derives WithST.staticRules (.annotated (.has Γ x A)))
    (ty : Derives WithST.staticRules (.annotated (.has Γ y A))) :
    let z := if b then x else y
    WithST.dyn.Step .eval (next,close[ST.caseBool A e x y]) (next,close[z]) ∧
      Derives WithST.staticRules (.annotated (.has Γ z A)) := by
  simp only [ST.caseBool,erase_app,erase_tapp,erase_op,subst_app,subst_op,v]
  have s : WithST.dyn.Step .eval (next,Erased.caseBool (Erased.op (.boolVal b)) close[x] close[y])
      (next,if b then close[x] else close[y]) := .root (.inr (.boolCase next b close[x] close[y]))
  cases b
  · exact ⟨s,ty⟩
  · exact ⟨s,tx⟩

/-- Comparison uses both region ID and address, independently of store contents. -/
theorem compare_step (Γ : Env WithST.ops n m) (s A : Ty WithST.ops n) {x y : Tm WithST.ops n m}
    {r i t j} (left : close[x] = loc r i) (right : close[y] = loc t j) :
    let b := ST.boolVal (E := WithST.ops) (n := n) (m := m) (r == t && i == j)
    WithST.dyn.Step .eval (next,close[ST.eqSTRef s A x y]) (next,close[b]) ∧
      Derives WithST.staticRules (.annotated (.has Γ b boolTy)) := by
  intro b
  constructor
  · simp only [ST.eqSTRef,op2,b,ST.boolVal,erase_app,erase_tapp,erase_op,subst_app,subst_op,left,right]
    exact .root (.inr (.compare next r i t j))
  · have c := primitive Γ (.boolVal (r == t && i == j))
    rw [scheme] at c
    have eq : substTy (fun i => tvar (Fin.elim0 i)) (boolTy (E := WithST.ops) (n := 0)) =
        boolTy (n := n) := by
      apply congrArg (Tree.node _); funext a; cases a
    rw [eq] at c
    exact annotated_iff.mpr c

theorem close_seq {a b} (σ : Fin a → Term b) (x y : Tm WithST.ops n a) :
    Untyped.subst σ (erase (Runtime.seq x y)) =
      Erased.seq (Untyped.subst σ (erase x)) (Untyped.subst σ (erase y)) := by
  change Untyped.subst σ (Erased.seq (erase x) (erase y)) = _
  unfold Untyped.subst Erased.seq TwoLevel.subst
  erw [Signature.Action.run_node]
  apply congrArg (Tree.node _)
  funext j; cases j <;> erw [TwoLevel.lift_term_zero] <;> rfl

/-- `seq` demands a value only for the first term. The result type is the second argument's type. -/
theorem seq_step {x y : Tm WithST.ops n m} {B}
    (v : WithST.dyn.Final .eval (next,close[x]))
    (ty : Derives WithST.staticRules (.annotated (.has Γ y B))) :
    WithST.dyn.Step .eval (next,close[Runtime.seq x y]) (next,close[y]) ∧
      Derives WithST.staticRules (.annotated (.has Γ y B)) := by
  rw [close_seq]
  exact ⟨.root (.inr (.force _ _ _ v)),ty⟩

theorem get_typed (Γ : Env WithST.ops n m) (s A : Ty WithST.ops n) :
    typingParts.Has Γ (tapp (tapp Runtime.getST s) A) (arr (stref s A) (st s A)) := by
  have c : typingParts.Has Γ Runtime.getST (renameTy Fin.elim0 (scheme .readSTRef)) :=
    .apply (.inr (.inr (.inr ⟨n,m,Γ,.inl ⟨rfl⟩⟩))) (fun j => nomatch j)
  rw [← typingParts.subst_id (renameTy _ _),typingParts.subst_rename,scheme] at c
  have g := typingParts.specialize (typingParts.specialize c s) A
  rw [typingParts.subst_arr,sub_stref,sub_st] at g
  exact g

theorem set_typed (Γ : Env WithST.ops n m) (s A : Ty WithST.ops n) :
    typingParts.Has Γ (tapp (tapp Runtime.setST s) A)
      (arr (stref s A) (arr A (st s (stref s A)))) := by
  have c : typingParts.Has Γ Runtime.setST (renameTy Fin.elim0 setScheme) :=
    .apply (.inr (.inr (.inr ⟨n,m,Γ,.inr (.inl ⟨rfl⟩)⟩))) (fun j => nomatch j)
  rw [← typingParts.subst_id (renameTy _ _),typingParts.subst_rename] at c
  unfold setScheme at c
  have g := typingParts.specialize (typingParts.specialize c s) A
  simp only [typingParts.subst_arr,sub_stref,sub_st] at g
  exact g

/-- When the reference argument of a read reaches a location, switch to the internal operation at
the same content type. -/
theorem read_step {s A ref r i}
    (t : Derives WithST.staticRules (.annotated (.has Γ ref (stref s A))))
    (addr : close[ref] = loc r i) :
    let a := app (tapp (tapp Runtime.getST s) A) ref
    WithST.dyn.Step .eval (next,close[ST.readSTRef s A ref]) (next,close[a]) ∧
      Derives WithST.staticRules (.annotated (.has Γ a (st s A))) := by
  intro a
  constructor
  · have get : close[Runtime.getST (E := WithST.ops) (n := n)] = Erased.getST := by
      apply congrArg (Tree.node _); funext j; cases j
    simp only [a,ST.readSTRef,op2,erase_app,erase_tapp,erase_op,subst_app,subst_op,addr,get]
    exact .root (.inr (.read next r i))
  · exact annotated_iff.mpr (typingParts.appTy (get_typed Γ s A) (annotated_iff.mp t))

/-- Receive the reference returned by `setST` in a continuation and return `()` from the public
operation. -/
theorem write_step {s A ref r i x}
    (t : Derives WithST.staticRules (.annotated (.has Γ ref (stref s A))))
    (addr : close[ref] = loc r i)
    (tx : Derives WithST.staticRules (.annotated (.has Γ x A))) :
    let put := app (app (tapp (tapp Runtime.setST s) A) ref) x
    let a := ST.bindM s (stref s A) unitTy put (lam (stref s A) (ST.ret s unitTy unitVal))
    WithST.dyn.Step .eval (next,close[ST.writeSTRef s A ref x]) (next,close[a]) ∧
      Derives WithST.staticRules (.annotated (.has Γ a (st s unitTy))) := by
  intro put a
  constructor
  · have set : close[Runtime.setST (E := WithST.ops) (n := n)] = Erased.setST := by
      apply congrArg (Tree.node _); funext j; cases j
    simp only [a,put,ST.writeSTRef,ST.bindM,ST.ret,unitVal,op2,erase_app,erase_tapp,erase_lam,
      erase_op,subst_app,Untyped.subst_lam,subst_op,addr,set]
    exact .root (.inr (.write next r i close[x]))
  · have tp : has Γ put (st s (stref s A)) := annotated_iff.mpr
      (typingParts.appTy (typingParts.appTy (set_typed Γ s A) (annotated_iff.mp t)) (annotated_iff.mp tx))
    have u := primitive (snoc Γ (stref s A)) .unitVal
    rw [scheme,sub_unit] at u
    exact bind_typed tp (annotated_iff.mpr (typingParts.lamTy
      (annotated_iff.mp (ret_typed s (annotated_iff.mpr u)))))

private theorem close_weaken (e : Tm WithST.ops n m) :
    Untyped.subst (Untyped.liftSub 1 δ) (erase (rename id Fin.castSucc e)) =
      Untyped.subst (k := 1) Fin.elim0 close[e] := by
  rw [erase_rename,Untyped.subst_rename,Untyped.subst_subst]
  apply congrArg (fun σ => Untyped.subst σ (erase e))
  funext i
  simp only [Function.comp_apply,Untyped.liftSub,addCases_one,snoc_castSucc]
  refine (TwoLevel.subst_id (Untyped.ops ⊕ₛ target)
    (Untyped.rename (Fin.castAdd 1) (δ i))).symm.trans ?_
  change Untyped.subst Untyped.var (Untyped.rename (Fin.castAdd 1) (δ i)) = _
  rw [Untyped.subst_rename]
  exact congrArg (fun σ : Fin 0 → Term 1 => Untyped.subst σ (δ i)) (funext fun j => nomatch j)

/-- Two update rules. Only strict update demands `f x` via `seq` before writing. Under call by
name, put the `f x` passed to the write under the same variable binders too. -/
theorem modify_step (strict : Bool) {s A ref f}
    (tr : Derives WithST.staticRules (.annotated (.has Γ ref (stref s A))))
    (tf : Derives WithST.staticRules (.annotated (.has Γ f (arr A A)))) :
    let src := if strict then ST.modifySTRef' s A ref f else ST.modifySTRef s A ref f
    let fx := app (rename id Fin.castSucc f) (var (Fin.last m))
    let write := ST.writeSTRef s A (rename id Fin.castSucc ref) fx
    let a := ST.bindM s A unitTy (ST.readSTRef s A ref)
      (lam A (if strict then Runtime.seq fx write else write))
    WithST.dyn.Step .eval (next,close[src]) (next,close[a]) ∧
      Derives WithST.staticRules (.annotated (.has Γ a (st s unitTy))) := by
  intro src fx write a
  constructor
  · have last : Untyped.subst (Untyped.liftSub 1 δ) (erase (var (E := WithST.ops)
        (n := n) (Fin.last m))) = Untyped.var 0 := by
      change Untyped.liftSub 1 δ (Fin.last m) = _
      simp only [Untyped.liftSub,addCases_one,snoc_last]; rfl
    cases strict <;>
      simp only [src,a,write,fx,ST.modifySTRef,ST.modifySTRef',ST.bindM,ST.readSTRef,ST.writeSTRef,
        op2,↓reduceIte,Bool.false_eq_true,erase_app,erase_tapp,erase_lam,erase_op,subst_app,
        subst_op,Untyped.subst_lam,close_seq,close_weaken,last]
    · exact .root (.inr (.modify next close[ref] close[f]))
    · exact .root (.inr (.modify' next close[ref] close[f]))
  · have read := primitive Γ .readSTRef
    rw [scheme] at read
    have g := typingParts.specialize (typingParts.specialize read s) A
    rw [typingParts.subst_arr,sub_stref,sub_st] at g
    have get : has Γ (ST.readSTRef s A ref) (st s A) :=
      annotated_iff.mpr (typingParts.appTy g (annotated_iff.mp tr))
    have lift {e B} (h : has Γ e B) : typingParts.Has (snoc Γ A) (rename id Fin.castSucc e) B := by
      have w := weaken (Ξ := snoc Γ A) id Fin.castSucc
        (fun i => (snoc_castSucc Γ A i).trans (TwoLevel.rename_id _ (Γ i)).symm) h
      have eq : renameTy id B = B := TwoLevel.rename_id _ B
      rw [eq] at w; exact annotated_iff.mp w
    have x := typingParts.varTy (snoc Γ A) (Fin.last m)
    rw [snoc_last] at x
    have value : typingParts.Has (snoc Γ A) fx A := typingParts.appTy (lift tf) x
    have put := primitive (snoc Γ A) .writeSTRef
    rw [scheme] at put
    have w := typingParts.specialize (typingParts.specialize put s) A
    simp only [typingParts.subst_arr,sub_stref,sub_st,sub_unit] at w
    have action : typingParts.Has (snoc Γ A) write (st s unitTy) :=
      typingParts.appTy (typingParts.appTy w (lift tr)) value
    refine bind_typed get (annotated_iff.mpr (typingParts.lamTy ?_))
    split
    · exact seq_typed value action
    · exact action

end

section
variable {p m : Nat} {R : Expr → Ty WithST.ops p → Ty WithST.ops p → Prop}

/-- §4.4. Describe value shapes by type. Polymorphic values retain the same shape for any type
argument. For functions require the result type's shape only if adding an argument still
yields a value. Choose `R` according to whether we check only reference shape or also
allocation in the current region. -/
private inductive Canonical (R : Expr → Ty WithST.ops p → Ty WithST.ops p → Prop) :
    Expr → Ty WithST.ops p → Prop where
  | ref {e s A} : R e s A → Canonical R e (stref s A)
  | poly {e C} : (∀ U, Canonical R e (typingParts.inst C U)) → Canonical R e (all C)
  | fn {f A B} : (∀ x, Demand.value (Untyped.app f x) = true →
      Canonical R (Untyped.app f x) B) → Canonical R f (arr A B)
  | unit : Canonical R (Erased.op .unitVal) unitTy
  | bool (b) : Canonical R (Erased.op (.boolVal b)) boolTy
  | pure {s A} (x) : Canonical R (Erased.ret x) (st s A)
  | bind {s A} (x f) : Canonical R (Erased.bindM x f) (st s A)
  | new {s A} (x) : Canonical R (Erased.newSTRef x) (st s A)
  | get {s A} (x) : Canonical R (getRef x) (st s A)
  | set {s A} (x y) : Canonical R (setRef x y) (st s A)

private theorem Canonical.apply {e C} (h : Canonical R e (all C)) (U) :
    Canonical R e (typingParts.inst C U) := by
  generalize eq : all C = T at h
  cases h <;> try cases eq
  case poly f =>
    cases congrFun (eq_of_heq (Tree.node.inj eq).2) ()
    exact f U

private theorem Canonical.cell {e s A} (h : Canonical R e (stref s A)) : R e s A := by
  generalize eq : stref s A = T at h
  cases h <;> try cases eq
  case ref f =>
    have args := eq_of_heq (Tree.node.inj eq).2
    cases congrFun args true
    cases congrFun args false
    exact f

private theorem Canonical.app {f x A B} (h : Canonical R f (arr A B))
    (v : Demand.value (Untyped.app f x) = true) : Canonical R (Untyped.app f x) B := by
  generalize eq : arr A B = T at h
  cases h <;> try cases eq
  case fn g =>
    cases congrFun (eq_of_heq (Tree.node.inj eq).2) false
    exact g x v

private theorem Canonical.quantify {n e C} (σ : Fin n → Ty WithST.ops p)
    (h : ∀ U, Canonical R e (substTy (snoc σ U) C)) :
    Canonical R e (substTy σ (all C)) := by
  rw [typingParts.subst_all]
  apply Canonical.poly
  intro U
  rw [typingParts.inst_lift]
  exact h U

private theorem canonical_primitive (b : Prim) (σ : Fin 0 → Ty WithST.ops p) :
    Canonical R (Erased.op b) (substTy σ (scheme b)) := by
  cases b <;> rw [scheme]
  case unitVal => rw [sub_unit]; exact .unit
  case boolVal b =>
    have eq : substTy σ boolTy = boolTy := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [eq]; exact .bool b
  all_goals
    repeat (apply Canonical.quantify; intro)
    simp only [typingParts.subst_arr,sub_st]
    repeat (apply Canonical.fn; intro x v)
    first
      | exact .pure _
      | exact .bind _ _
      | exact .new _
      | (rename_i v; exact Bool.noConfusion (show false = true from v))

private def Tracks (R : Expr → Ty WithST.ops p → Ty WithST.ops p → Prop)
    (Γ : Env WithST.ops n m) (e : Tm WithST.ops n m) (A : Ty WithST.ops n) : Prop :=
  ∀ (σ : Fin n → Ty WithST.ops p) (δ : Fin m → Expr),
    (∀ i, Canonical R (δ i) (substTy σ (Γ i))) →
    Demand.value (Untyped.subst δ (erase e)) = true →
      Canonical R (Untyped.subst δ (erase e)) (substTy σ A)

private theorem tracks {Γ : Env WithST.ops n m} {e A} {H : Ty WithST.ops p}
    (hidden : ∀ r j B, R (loc r j) H B)
    (h : typingParts.Has Γ e A) : Tracks R Γ e A := by
  refine typingParts.induct (P := Tracks R) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,b,⟨rfl⟩⟩ | ⟨n,m,Γ,u⟩) _ ih
    · intro σ δ _ _
      have eq : Untyped.subst δ (erase (Fix.fix (E := WithST.ops) (n := n))) = Fix.erased := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]
      unfold Fix.scheme
      apply Canonical.quantify
      intro U
      rw [typingParts.subst_arr]
      exact .fn fun _ v => Bool.noConfusion (show false = true from v)
    · intro σ δ _ _
      rw [erase_op,subst_op,typingParts.subst_rename]
      exact canonical_primitive b _
    rcases u with eq | eq | ⟨D,T,(⟨W,x,eq⟩ | ⟨r',k,W,h,x,eq⟩)⟩ | ⟨x,y,B,C,eq⟩
    all_goals obtain ⟨rfl⟩ := eq; intro σ δ ok he
    · have eq : Untyped.subst δ (erase (Runtime.getST (E := WithST.ops) (n := n))) = Erased.getST := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq,typingParts.subst_rename,scheme]
      apply Canonical.quantify; intro
      apply Canonical.quantify; intro
      rw [typingParts.subst_arr,sub_st]
      exact .fn fun x _ => .get x
    · have eq : Untyped.subst δ (erase (Runtime.setST (E := WithST.ops) (n := n))) = Erased.setST := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq,typingParts.subst_rename]
      unfold setScheme
      apply Canonical.quantify; intro
      apply Canonical.quantify; intro
      rw [typingParts.subst_arr,typingParts.subst_arr,sub_st]
      exact .fn fun x _ => .fn fun y _ => .set x y
    all_goals try exact Bool.noConfusion (show false = true from he)
    -- The state type bound by `hide` cannot occur in the outer result type.
    let τ : Fin (n+D.regions) → Ty WithST.ops p := Fin.addCases σ (fun _ => H)
    have outer (B : Ty WithST.ops n) :
        substTy τ (renameTy (Fin.castAdd D.regions) B) = substTy σ B := by
      rw [typingParts.subst_rename]; simp only [τ,Fin.addCases_left]
    change Demand.value (Untyped.subst δ (resolve D (erase x))) = true at he
    change Canonical R (Untyped.subst δ (resolve D (erase x))) _
    unfold resolve at he ⊢
    rw [Untyped.subst_subst] at he ⊢
    rw [← outer T]
    refine ih (0 : Fin 1) τ _ ?_ he
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Function.comp_apply,extendStore,Fin.addCases_left,outer]
      exact ok i
    | right i =>
      have localTy : substTy τ (tvar (Fin.natAdd n (D.address i).1)) = H := by
        change τ _ = _; simp only [τ,Fin.addCases_right]
      simp only [Function.comp_apply,extendStore,Fin.addCases_right,sub_stref,localTy,subst_loc]
      exact .ref (hidden _ _ _)
  · intro n m Γ i σ δ ok _; exact ok i
  · intro n m Γ A b B ih σ δ _ _
    rw [typingParts.subst_arr,erase_lam,Untyped.subst_lam]
    exact .fn fun _ v => Bool.noConfusion (show false = true from v)
  · intro n m Γ f x A B _ ihf _ σ δ ok eq
    rw [erase_app,subst_app] at eq ⊢
    have v : Demand.value (Untyped.subst δ (erase f)) = true := by
      cases vf : Demand.value (Untyped.subst δ (erase f)) with
      | true => rfl
      | false => exact Bool.noConfusion ((Demand.app_not_value vf _).symm.trans eq)
    have t := ihf σ δ ok v
    rw [typingParts.subst_arr] at t
    exact t.app eq
  · intro n m Γ b C ih σ δ ok eq
    apply Canonical.quantify
    intro U
    refine ih (snoc σ U) δ ?_ eq
    intro i
    simp only [Parts.weaken,typingParts.subst_rename,snoc_castSucc]
    exact ok i
  · intro n m Γ e B C ih σ δ ok eq
    have poly := ih σ δ ok eq
    rw [typingParts.subst_all] at poly
    rw [typingParts.subst_inst]
    exact poly.apply _

section
variable {Γ : Env WithST.ops n m} {δ : Fin m → Expr} {e : Tm WithST.ops n m}
    (refs : ∀ i, (∃ s A, Γ i = stref s A) ∧ ∃ r j, δ i = loc r j)
    (v : Demand.value (Untyped.subst δ (erase e)) = true)
include refs v

private theorem canonical {A} (ty : has Γ e A) :
    Canonical (fun z _ _ => ∃ r j, z = loc r j) (Untyped.subst δ (erase e)) A := by
  rw [← typingParts.subst_id A]
  refine tracks (H := unitTy) (fun r j _ => ⟨r,j,rfl⟩) (annotated_iff.mp ty) tvar δ ?_ v
  intro i
  obtain ⟨⟨s,B,eq⟩,addr⟩ := refs i
  rw [typingParts.subst_id,eq]
  exact .ref addr

theorem canonical_ref {s A} (ty : Derives WithST.staticRules (.annotated (.has Γ e (stref s A)))) :
    ∃ r j, Untyped.subst δ (erase e) = loc r j :=
  (canonical refs v ty).cell

theorem canonical_unit (ty : Derives WithST.staticRules (.annotated (.has Γ e unitTy))) :
    Untyped.subst δ (erase e) = Erased.op .unitVal := by
  have h := canonical refs v ty
  generalize eq : unitTy (E := WithST.ops) (n := n) = T at h
  generalize Untyped.subst δ (erase e) = x at h ⊢
  cases h <;> first | rfl | cases eq

theorem canonical_bool (ty : Derives WithST.staticRules (.annotated (.has Γ e boolTy))) :
    ∃ b, Untyped.subst δ (erase e) = Erased.op (.boolVal b) := by
  have h := canonical refs v ty
  generalize eq : boolTy (E := WithST.ops) (n := n) = T at h
  generalize Untyped.subst δ (erase e) = x at h ⊢
  cases h <;> first | exact ⟨_,rfl⟩ | cases eq

/-- §4.4. Neither `readSTRef` nor `writeSTRef` is a value until the reference has been matched.
Only the corresponding internal operations remain in values passed to execution. -/
theorem canonical_action {s A} (ty : Derives WithST.staticRules (.annotated (.has Γ e (st s A)))) :
    let x := Untyped.subst δ (erase e)
    (∃ u, x = Erased.ret u) ∨ (∃ u f, x = Erased.bindM u f) ∨
      (∃ u, x = Erased.newSTRef u) ∨ (∃ u, x = getRef u) ∨ (∃ u w, x = setRef u w) := by
  have h := canonical refs v ty
  generalize eq : st s A = T at h
  generalize Untyped.subst δ (erase e) = x at h ⊢
  cases h <;> try cases eq
  · exact .inl ⟨_,rfl⟩
  · exact .inr (.inl ⟨_,_,rfl⟩)
  · exact .inr (.inr (.inl ⟨_,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_,_,rfl⟩)))

end

/-- A reference value with state type `s` points to a location of the same type in the
environment. Since local variables of `hide` can be instantiated with types distinct from `s`,
they cannot determine the result region. -/
theorem canonical_region {Γ : Env WithST.ops n m} {δ : Fin m → Expr}
    {e : Tm WithST.ops n m} {s A r k}
    (name : Fin n → Nat)
    (refs : ∀ i, ∃ j B l, Γ i = stref (tvar j) B ∧ δ i = loc (name j) l)
    (ty : Derives WithST.staticRules (.annotated (.has Γ e (stref s A))))
    (addr : Untyped.subst δ (erase e) = loc r k) :
    ∃ j, s = tvar j ∧ r = name j := by
  obtain ⟨H,ne⟩ : ∃ H : Ty WithST.ops n, H ≠ s := by
    by_cases h : unitTy = s
    · exact ⟨boolTy,by rw [← h]; intro eq; cases eq⟩
    · exact ⟨unitTy,h⟩
  let R := fun (z : Expr) (T _ : Ty WithST.ops n) =>
    z = loc r k → T = s → ∃ j, s = tvar j ∧ r = name j
  have hidden : ∀ u v B, R (loc u v) H B := fun _ _ _ _ h => (ne h).elim
  have fact := tracks hidden (annotated_iff.mp ty) tvar δ (by
    intro i
    obtain ⟨j,B,l,t,a⟩ := refs i
    rw [typingParts.subst_id,t,a]
    apply Canonical.ref
    intro eq h
    exact ⟨j,h.symm,(Demand.Form.location.inj (congrArg Demand.form eq)).1.symm⟩)
    (by rw [addr]; rfl)
  rw [typingParts.subst_id] at fact
  exact fact.cell addr rfl

/-- §4.4. If a reference argument erases to a location, the current heap contains a cell of the
same content type, even through type applications or retired region declarations. -/
theorem active_location {r : Nat} (Γ : Env WithST.ops n m)
    (W : StoreTy WithST.ops n (D.active r k)) (δ : Fin m → Expr)
    (refs : ∀ i, ∃ s A, Γ i = stref s A)
    {x : Body WithST.ops n m (D.active r k)} {A t j}
    (ty : Derives WithST.staticRules (.annotated (.has (extendStore Γ (D.active r k) W) x
      (stref (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) A))))
    (addr : Untyped.subst δ (resolve (D.active r k) (erase x)) = loc t j) :
    t = r ∧ ∃ i : Fin k, j = i.val ∧ W (i.castAdd D.cells) = A := by
  let L := D.active r k
  let a := Fin.natAdd n (0 : Fin (D.regions+1))
  let R := fun (z : Expr) (s B : Ty WithST.ops (n+L.regions)) =>
    z = loc t j → s = tvar a → t = r ∧ ∃ i : Fin k, j = i.val ∧ W (i.castAdd D.cells) = B
  have hidden : ∀ u v B, R (loc u v) unitTy B := by intro u v B _ eq; cases eq
  unfold resolve at addr
  rw [Untyped.subst_subst] at addr
  have v := congrArg Demand.value addr
  have fact := tracks hidden (annotated_iff.mp ty) tvar _ (by
    intro i
    erw [typingParts.subst_id]
    have ref : ∃ s B, extendStore Γ (D.active r k) W i = stref s B := by
      cases i using Fin.addCases with
      | left i =>
        obtain ⟨s,B,e⟩ := refs i
        simp only [extendStore,Fin.addCases_left,e,ren_stref]
        exact ⟨_,_,rfl⟩
      | right i =>
        simp only [extendStore,Fin.addCases_right]
        exact ⟨_,_,rfl⟩
    obtain ⟨s,B,b⟩ := ref
    erw [b]
    apply Canonical.ref
    intro eq es
    subst s
    obtain ⟨u,cell,content⟩ := active_address Γ W i B b
    change Untyped.subst δ (resolve L (Untyped.var i)) = loc t j at eq
    erw [cell,subst_loc] at eq
    have tag := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Tree.node.inj eq).1))
    obtain ⟨rfl,rfl⟩ := Erased.Op.loc.inj tag
    exact ⟨rfl,u,rfl,content⟩) v
  erw [typingParts.subst_id] at fact
  exact fact.cell addr rfl

end

section
local notation "ι" => Signature.extendRight Runtime.ops

/-- Extract a region ID bound and an annotated term of the same type from typing after erasure. -/
theorem eval_ok {n e A} : OK WithST .eval (n,e) A ↔
    issued n e ∧ ∃ t : Closed WithST.ops, erase t = e ∧
      Derives WithST.staticRules (.annotated (.has Fin.elim0 t (ι A))) := by
  constructor
  · intro h
    change Derives WithST.staticRules (.running n e (ι A)) at h
    cases h with
    | apply s ps =>
      rcases s with (s | s) | (⟨_,_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,t,_,ok,⟨eq⟩⟩ | ⟨_,_,_,_,_,_,_,_,_,⟨eq⟩⟩)
      · cases s
      · cases s
      all_goals cases eq
      exact ⟨ok.down,t,rfl,ps (0 : Fin 1)⟩
  · rintro ⟨ok,t,rfl,h⟩
    refine .apply (.inr (.inr (.inr (.inl ⟨n,t,ι A,⟨ok⟩,⟨rfl⟩⟩)))) ?_
    intro j; change Fin 1 at j; rw [Subsingleton.elim j 0]; exact h

abbrev publicParts : Parts :=
  ⟨WithST.source, { Fragment.empty with rules := Fix.component.rules ⊕ᵢ primitives }⟩

theorem public_derivation {j} (h : Derives WithST.staticRules (.source j)) :
    Derives publicParts.rules j := by
  generalize eq : Erased.Judgment.source j = u at h
  induction h generalizing j with
  | apply s _ ih =>
    rcases s with (s | s) | (⟨_,s,e⟩ | ⟨_,_,e⟩ | ⟨_,_,_,_,⟨e⟩⟩ | ⟨_,_,_,_,_,_,_,_,_,⟨e⟩⟩)
    · cases s
    · cases s
    all_goals cases e; cases eq
    exact .apply s (fun i => ih i rfl)

private theorem ext_tvar (j : Fin n) : ι (tvar (E := WithST.source) j) = tvar j := by
  simp only [tvar,TwoLevel.tvar,Signature.extendRight_var]

private theorem ext_rename {p} (f : Fin n → Fin p) (A : Ty WithST.source n) :
    ι (renameTy f A) = renameTy f (ι A) :=
  TwoLevel.extendRight_rename Runtime.ops (s := .ty) (γ := fun _ => n)
    (δ := fun _ => p) (fun _ => f) A

private theorem ext_scheme (p : Prim) : ι (scheme (E := WithST.source) p) = scheme p := by
  have ea {n} (A : Ty WithST.source (n+1)) : ι (all A) = all (ι A) := rfl
  have es {n} (s A : Ty WithST.source n) : ι (st s A) = st (ι s) (ι A) := by
    apply congrArg (Tree.node _); funext j; cases j <;> rfl
  have er {n} (s A : Ty WithST.source n) : ι (stref s A) = stref (ι s) (ι A) := by
    apply congrArg (Tree.node _); funext j; cases j <;> rfl
  have eu {n} : ι (unitTy (E := WithST.source) (n := n)) = unitTy := by
    apply congrArg (Tree.node _); funext j; cases j
  have eb {n} : ι (boolTy (E := WithST.source) (n := n)) = boolTy := by
    apply congrArg (Tree.node _); funext j; cases j
  cases p <;> simp only [scheme,ea,Parts.extend_arr,es,er,eu,eb,ext_tvar]

/-- Embed public rule derivations into runtime syntax. For type application commute substitution
for the last type variable with syntax extension. -/
theorem annotate {m} {Γ : Env WithST.source n m} {e A}
    (h : Derives WithST.staticRules (.source (.has Γ e A))) :
    Derives WithST.staticRules (.annotated (.has (ι ∘ Γ) (ι e) (ι A))) := by
  apply annotated_iff.mpr
  refine publicParts.extend_has Runtime.ops typingParts.extra ?_ (public_derivation h)
  · rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,p,⟨rfl⟩⟩) _ _
    all_goals dsimp only
    · have fix : ι (Fix.fix (E := WithST.source) (n := n) (m := m)) = Fix.fix := by
        apply congrArg (Tree.node _); funext j; cases j
      have ty : ι (Fix.scheme (E := WithST.source) (n := n)) = Fix.scheme := by
        change all (ι (arr _ _)) = _
        rw [Parts.extend_arr,Parts.extend_arr,ext_tvar]; rfl
      erw [fix,ty]
      exact .apply (.inr (.inl ⟨n,m,_,⟨rfl⟩⟩)) (fun j => nomatch j)
    · have op : ι (ST.op (E := WithST.source) (n := n) (m := m) p) = ST.op p := by
        apply congrArg (Tree.node _); funext j; cases j
      erw [op,ext_rename,ext_scheme]
      exact .apply (.inr (.inr (.inl ⟨n,m,_,p,⟨rfl⟩⟩))) (fun j => nomatch j)

theorem compile_ok {e A} (h : Typed e A) : OK WithST .eval (0,compile e) A := by
  have t := annotate (Γ := Fin.elim0) (e := e) (A := A) h
  have eq : ι ∘ (Fin.elim0 : Env WithST.source 0 0) = Fin.elim0 := funext fun i => nomatch i
  rw [eq] at t
  exact eval_ok.mpr ⟨issued.compile e,ι e,rfl,t⟩

theorem beta_ok {n A b x T}
    (t : Derives WithST.staticRules (.annotated (.has Fin.elim0 (app (lam A b) x) (ι T))))
    (h : issued n (erase (app (lam A b) x))) :
    WithST.dyn.Step .eval (n,erase (app (lam A b) x)) (n,erase (subst tvar (snoc var x) b)) ∧
      OK WithST .eval (n,erase (subst tvar (snoc var x) b)) T := by
  obtain ⟨step,ty⟩ := beta_preservation Fin.elim0 n Untyped.var t
  have id (e : Expr) : Untyped.subst Untyped.var e = e := TwoLevel.subst_id (Untyped.ops ⊕ₛ target) e
  rw [id,id] at step
  exact ⟨step,eval_ok.mpr ⟨(issued_step step h).2,_,rfl,ty⟩⟩

/-- Erase a public term at `.start` only once. The remaining finite sequence, including arbitrary
intermediate configurations, reduces to preservation and progress for `.eval`. -/
theorem soundness_of_eval (h : SoundnessAt WithST .eval) : Soundness WithST := by
  obtain ⟨progress,preserve⟩ := (soundness_iff WithST .eval).mp h
  apply (soundness_iff WithST .start).mpr
  constructor
  · rintro (e | z) A t
    · exact .inr ⟨_,.root (.inr (.eraseTypes e))⟩
    · rcases progress z A t with v | ⟨d,s⟩
      · refine .inl (.apply (.inr (.inl ⟨z,⟨rfl⟩⟩)) ?_)
        intro j; change Fin 1 at j; rw [Subsingleton.elim j 0]; exact v
      · exact .inr ⟨_,.under (D := WithST.dyn) (i := .eval) (c := z) (d := d)
          (.inr .executing) s⟩
  · suffices ∀ i : WithST.dyn.Mode, i = .start → PreservationAt WithST i from this .start rfl
    intro i eq c d A t step
    cases step with
    | root r =>
      rcases r with r | r
      · cases r
        contradiction
      · cases r <;> cases eq
        exact compile_ok t
    | @under i _ x y f step =>
      rcases f with f | f
      · cases f
        contradiction
      · cases f <;> cases eq
        exact preserve x y A t step

end

end Languages.SystemF.WithST
