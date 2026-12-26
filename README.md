# ets

> [!NOTE]
> All content in this repository was generated entirely by an LLM (GPT-6.3 Astra).

`ets` is a Lean project studying type safety, conformance to specifications and preservation of purity when adding APIs to a base language. One Lean package contains the general-purpose `ExtensibleTypeSystem` (ETS) library and the languages, APIs and proofs built with it.

The base language defines how it accepts extensions. Once you select APIs and assemble a language, the ETS definitions determine the progress, preservation and soundness propositions to prove for that language. Each base language determines how to compose proofs.

## Usage

Run `lake build` in this directory. `lake test` checks substitution under binders, derivations spanning the base and extensions, API composition and the three guarantees. Save each example in a separate file and check it with `lake env lean filename.lean`.

| Module to `import` | Purpose |
|---|---|
| `ExtensibleTypeSystem.Core` | Inductive structures, reduction, languages, progress, preservation and soundness |
| `ExtensibleTypeSystem` | The core plus rule notation, binding, substitution and composition of languages and proofs |
| `ExtensibleTypeSystem.Commands` | Display definitions and check proofs |
| `ExtensibleTypeSystem.Libraries.Noninterference` | `Dynamics.Segment.context_iff` extracts a segment inside an evaluation context, preserving step count and observation trace |
| `ExtensibleTypeSystem.Libraries.Simulation` | `Fresh.Simulation.forward` and `Fresh.Simulation.backward` prove preservation and reflection of convergence between evaluations with corresponding issued IDs |
| `Languages` | Definitions and proofs for STLC, System F, System FC and the counter, plus API definitions |
| `Languages.SystemF.Composition` | Call-by-name System F extended with `fix`, ST and STRef |
| `Languages.SystemF.Safety.Store` | Store types before and after ST execution and safety propositions after type erasure |
| `Languages.SystemF.Safety.Progress` | Type safety and reference isolation (Theorem 1) |
| `Languages.SystemF.LocalState.Laws` | Noninterference and equations for local computations (Theorem 2) |
| `Languages.SystemF.Backtranslation.Adequacy` | Theorem 3 and Corollary 4 without strict updates |
| `Languages.SystemF.Counterexample.Definability` | Counterexamples to Theorem 3 and Corollary 4 with strict updates |
| `Languages.SystemFC.System` | Unextended System FC and hypotheses for its guarantees |
| `Languages.SystemFC.Safety` | Proofs of preservation, consistency, progress and soundness for unextended System FC |
| `Languages.SystemFC.Composition` | Language families extended with ST, STRef and delimited continuations |
| `Languages.SystemFC.LocalState.Safety` | Type safety and region isolation for System FC + ST (Theorem 1) |
| `Languages.SystemFC.LocalState.Equivalence` | Noninterference and equations for local computations in System FC + ST (Theorem 2) |
| `Languages.SystemFC.Consistency`, `Languages.SystemFC.Erasure` | System FC consistency, type rewriting and type erasure |

## Checking a composed language

In the counter example, `n : b` means `n ≤ b`. A base step decrements a positive integer by one. `Reset` adds `4 → 0`, and `Pause` adds `2 → 2`. `Pause` includes its dependency `Reset`. The counter composition operator `⊞` keeps only the first component with a given sequence of starting values and transition table.

```lean
import Languages
import ExtensibleTypeSystem.Commands
open ETS Languages.Counter

abbrev demo := counter (Pause ⊞ Reset)
example : demo = counter [Reset.extension, Pause.extension] := rfl
example : Soundness demo := WithPause.soundness
example : demo.dyn.Step () 5 1 := resetUnder

#print Pause
#print_language WithPause
#check_language WithPause
#check_language Languages.STLC.Base
#check_language Languages.SystemF.Base
```

In `resetUnder`, a frame adds one to both sides of `4 → 0` to give `5 → 1`. The self-transition introduced by `Pause` shows why soundness does not imply termination.

`#check_language L` checks the types of the following three theorems and their axiom dependencies. It permits `propext`, `Classical.choice` and `Quot.sound`. You can refer to all propositions and theorems as ordinary Lean expressions without importing the checking commands.

| Theorem | Proposition | Guarantee |
|---|---|---|
| `L.progress` | `ETS.Progress L` | A configuration well typed at the initial judgment is final or can take a step. |
| `L.preservation` | `ETS.Preservation L` | At every evaluation judgment, the same specification holds before and after a step. |
| `L.soundness` | `ETS.Soundness L` | Every configuration reached in finitely many transitions from a configuration well typed at the initial judgment satisfies the same specification and is final or can take a step. |

Use `#print_language` to inspect the initial judgment, configurations, specification to preserve, corresponding static judgment and rules. Follow individual definitions with `#print`. Lean's checks alone cannot tell you whether the rules describe the intended language or whether existing terms retain their behavior.

`#print_guarantees` also displays unproved propositions. For example, `Increment` adds a step `0 → 1` that violates the bound `0`.

```lean
import Languages
import ExtensibleTypeSystem.Commands
open Languages.Counter

#print_guarantees Overflow
example : ¬ ETS.Preservation Overflow := overflow
```

## Writing inference rules as expressions

Enable the notation with `open ETS`. The rule `[p, q] ─── j` has premises `p` and `q` and conclusion `j`. The rule `[] ─── j` has no premises. The following example writes the STLC application rule two ways and checks both against the base definition.

```lean
import Languages.STLC.System
open ETS Languages.STLC
variable {E : Languages.STLC.Syntax} {m : Nat}
local notation:40 Γ:41 " ⊢ " e:41 " ∶ " A:41 => Judgment.has Γ e A
local infixr:70 " ⇒ₜ " => arr
local infixl:75 " ·ₐ " => app

def appTy (Γ : Env E m) (f x : Tm E m) (A B : Ty E) : IC (Judgment E) :=
  [Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B

example (Γ : Env E m) (f x : Tm E m) (A B : Ty E) :
    appTy Γ f x A B =
      IC.inferFrom [Judgment.has Γ f (arr A B), Judgment.has Γ x A]
        (Judgment.has Γ (app f x) B) := rfl

example (Γ : Env E m) (f x : Tm E m) (A B : Ty E) :
    typing (.appTy m Γ f x A B) = appTy Γ f x A B := rfl
```

`⋃ᵢ x : A, r x` denotes `IC.collect (fun x : A => r x)` and `R ⊕ᵢ S` denotes `IC.sum R S`. Derive each premise in the composed system. If the number of premises depends on an argument, pass the position type and the judgment at each position directly to `IC.inferEach`.

```lean
import ExtensibleTypeSystem
open ETS

def successor : IC Nat := ⋃ᵢ n : Nat, [n] ─── n + 1
def zero : IC Nat := [] ─── 0
def allBelow (n : Nat) : IC Nat := IC.inferEach ⟨Fin n, Fin.val⟩ n

example : Derives (successor ⊕ᵢ zero) 1 := by
  refine .apply (.inl ⟨0, ⟨rfl⟩⟩) ?_
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact .apply (.inr ⟨rfl⟩) (fun p => nomatch p)
```

## Syntax and binding

In `Binding.Signature`, `Op` specifies constructors and `children` specifies child positions and their binders. The child sequences `⟪⟫`, `⟪x⟫` and `⟪x, y⟫` are functions on `Empty`, `Unit` and `Bool`, respectively. For binary constructors `true` selects the left and `false` the right. Use `Fin n`, for example, for arbitrary arity.

In System F, `lam` takes a type and a body binding one term variable. `tabs` binds one type variable. Number variables from the outside in, appending new variables at the end.

```lean
import Languages.SystemF.System
open ETS Languages.SystemF
variable {E : Languages.SystemF.Syntax}

def identity : Tm E 0 0 := tabs (lam (tvar 0) (var 0))
example {n m : Nat} (A : Ty E n) (e : Tm E n (m+1)) :
    lam A e = ((ops ⊕ₛ E).node (.inl Op.lam) ⟪A, e⟫ : Tm E n m) := rfl

#check Binding.TwoLevel.subst_subst
#check Binding.Visibility.subst_subst
```

`Binding.TwoLevel` handles the two levels of types and terms. Use `Binding.Visibility` to specify which variable sorts each category can see. Both provide two identity laws and four composition laws for renaming and substitution over arbitrary syntax signatures. Preservation of typing requires a separate proof.

## Extensions that use types from another API

In this STLC example, `atoms` adds a type constant and `tokens` a term constant. Since `tokenRules` takes both injection paths as arguments, the same rules work in different composition orders. `⊕ₛ` sums syntax signatures and `⊕ₗ` composes semantic components. `assemble` combines the base component `host E` on the left with the component supplied as an argument on the right.

```lean
import Languages.STLC.Safety
open ETS Languages.STLC

inductive Atom : Binding.TwoLevel.Cat → Type where | atom : Atom .ty
inductive Token : Binding.TwoLevel.Cat → Type where | token : Token .tm

def atoms : Languages.STLC.Syntax where
  Op := Atom
  children _ := ⟨Empty, ⟪⟫⟩
def tokens : Languages.STLC.Syntax where
  Op := Token
  children _ := ⟨Empty, ⟪⟫⟩

variable {E : Languages.STLC.Syntax}
def atom (p : atoms.Path E) : Ty E :=
  (Binding.Signature.Path.right (D := ops) p).node Atom.atom ⟪⟫
def token (q : tokens.Path E) {m : Nat} : Tm E m :=
  (Binding.Signature.Path.right (D := ops) q).node Token.token ⟪⟫

def tokenRules (p : atoms.Path E) (q : tokens.Path E) : Component E :=
  { Fragment.empty with
    rules := ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E m, [] ─── Judgment.has Γ (token q) (atom p)
    values := fun _ => IC.facts (fun x => x.2 = token q) }

abbrev ext := atoms ⊕ₛ tokens
abbrev parts : Parts := ⟨ext, tokenRules (.left .here) (.right .here)⟩
abbrev a : Ty ext := atom (.left .here)
abbrev t {m} : Tm ext m := token (.right .here)

theorem typed (Γ : Env ext m) : parts.Has Γ t a :=
  .apply (.inr ⟨m, Γ, ⟨rfl⟩⟩) (fun i => nomatch i)

def call : Tm ext 0 := app (lam a (var 0)) t
example : OK parts.lang () call a :=
  parts.appTy (parts.lamTy (parts.varTy (Binding.snoc Fin.elim0 a) 0)) (typed _)
example : parts.lang.dyn.Step () call t := .root (.inl (.beta a (var 0) t))
```

The two `example` declarations show typing and a step for `call`. In STLC and System F, `assemble` uses a single evaluation judgment. To obtain progress and preservation for the entire extended language, supply `Parts.compose` with these proofs:

1. `Compatible`: Additional typing rules respect renaming and substitution, and derivations for base terms admit inversion by the base rules.
2. `Cases (Ready …)`: If the conclusion of an added rule types a closed term, it can step or is a value that retains progress even under type-compatible eliminations.
3. `Guarantees.Roots` and `Guarantees.Frames`: The added root rules and frames each satisfy their respective preservation conditions.

Use `ETS.soundness_of` to derive soundness from both results. These conditions suffice for this proof method. With multiple APIs, split the proof by component using `IC.Cases.sum`. Each component uses the composed system for premises and induction hypotheses.

## Evaluation judgments and contexts

The `values` field of `Fragment` receives the composed static derivations. `Frame` and `fill` can additionally refer to final forms, and `root` can also refer to all frames and their actions. After composing components with `⊕ₗ`, pass the initial and typing judgments to `Fragment.language`.

To add evaluation judgments, pass `Fragment.embed` a map of judgments and a proof that it preserves configuration types. Through `Segments`, a root rule can specify the endpoint judgments, the action of forbidden frames and the result of filling the hole. Intermediate judgments may include those introduced by other APIs. The exclusion condition identifies single-frame actions returning to the same judgment by extensional equality. Use `Guarantees.compose` for proofs spanning multiple evaluation judgments.

## System F + fix + ST

`Languages.SystemF.WithFix` extends System F with a polymorphic fixed point. `WithST` adds ST and STRef to the same typing rules and evaluates terms by name after type erasure. This example allocates a reference inside `runST` and reads its contents. `tabs` binds the state variable `s` and `lam` binds the reference.

```lean
import Languages.SystemF.LocalState.Laws
import Languages.SystemF.Counterexample.Definability
import Languages.SystemF.Backtranslation.Adequacy
import ExtensibleTypeSystem.Commands
open Languages.SystemF Languages.SystemF.ST

#check_language Languages.SystemF.WithFix

def program : Closed WithST.source :=
  runST unitTy (tabs (
    let s := tvar (E := WithST.source) (n := 1) 0
    let ref := stref s unitTy
    bindM s ref unitTy (newSTRef s unitTy unitVal)
      (lam ref (readSTRef s unitTy (var 0)))))

#check WithST.Typed program unitTy
#check WithST.initial program
#check Erased.compile program
#print_language Languages.SystemF.WithST
#check_language Languages.SystemF.WithST
#check WithST.typeSafety
#check WithST.access_isolated
#check WithST.noninterference
#check WithST.replay
#check WithST.supply_independent
#check WithST.run_pure_equiv
#check WithST.run_write_read_equiv
#check WithST.NoStrict.contextualPreservation
#check WithST.NoStrict.oldDefinability
#check WithST.not_contextualPreservation
#check WithST.not_oldDefinability
#check WithST.erasureSafety
#check WithST.Allocation.cell 0 0 (unitTy : Ty WithST.ops 0)
#check WithST.Instrumented.Exec.newRef
#check WithST.Instrumented.Eval.specialize
#check WithST.Instrumented.Fault.action
#print Languages.SystemF.WithST.extensions
#print Languages.SystemF.WithST.PureSafety
#print Languages.SystemF.WithST.ExecutionSafety
#print Languages.SystemF.WithST.PureCompatibility
#print Languages.SystemF.WithST.ExecutionCompatibility
#print Languages.SystemF.WithST.ErasureSafety
```

`WithST.source` cannot express runtime regions or addresses directly. `WithST.Typed` states that the public term itself is well typed. `#check` does not prove the proposition. The first step from `WithST.initial` erases types. Each `runST` starts with an empty local store and discards it on exit.

`newSTRef` creates a reference without evaluating its initial contents. `readSTRef r` and `writeSTRef r x` inspect `r` when evaluating the action to weak head normal form. The cell is read or written when the action executes. `writeSTRef` stores `x` unevaluated and returns `()`.

`modifySTRef` writes the update result without evaluating it. `modifySTRef'` evaluates the erased update result to weak head normal form. For example, if the result is `Λa. e`, the type abstraction itself is a value in `WithFix`, whereas strict update in `WithST` waits until the erasure of `e` reaches a value before writing. Under call by name in `WithST`, reading the stored expression later may evaluate it again. Evaluation counts and memory use differ from systems such as GHC that share results.

`eqSTRef` and `neSTRef` compare reference identity. Use `caseUnit` on unit results of writes and `caseBool` on Boolean comparison results. `caseBool A e x y` selects `x` if `e` is true and `y` if false.

`#check_language` checks the proofs of progress, preservation and soundness for `WithST` and their axiom dependencies. For the initial, ordinary evaluation and ST execution judgments, `WithST.soundnessAt` guarantees that finite executions preserve the original type and end at a final form or a configuration that can step. Only the ST execution result type may refer to the local state type.

`WithST.typeSafety` and `WithST.access_isolated` give the conclusions of [Theorem 1](docs/research/system-f-fix-st.md). Finite executions from typed closed public terms preserve cell types in each heap. Reads and writes target only cells allocated in the region executing the operation.

In Theorem 2, `WithST.noninterference` and `WithST.replay` show that finite sequences up to the return of a value by ordinary evaluation can be replayed even after replacing suspended heaps. By `WithST.supply_independent`, convergence of a closed public term is independent of the first region ID used.

`WithST.Contextual` means agreement on convergence in every typed public context returning unit. Both equations of Theorem 2 hold even if the initial term `u` or the written term `v` diverges.

- `run_pure_equiv`: `Public.runPure A u` executes `pure u` inside `runST` and is contextually equivalent to `u`.
- `run_write_read_equiv`: `Public.runWriteRead A u v` creates a reference initialized with `u`, writes `v` and reads it back. The term is contextually equivalent to `v`.

`WithST.NoStrict` requires that the public term contain no occurrence of strict update `modifySTRef'`, even as an unapplied constant or under a binder. It permits non-strict update `modifySTRef` and reference comparison `eqSTRef`.

- `WithST.NoStrict.contextualPreservation` (Theorem 3): No typed public context satisfying `NoStrict` can distinguish two closed terms contextually equivalent in `WithFix`.
- `WithST.NoStrict.oldDefinability` (Corollary 4): If a closed `WithST` term has a `WithFix` type and satisfies `NoStrict`, then there is a closed `WithFix` term of the same type such that the two terms agree on convergence in every typed public context satisfying `NoStrict`.

The conclusions of Theorem 3 and Corollary 4 fail in full `WithST`, which permits strict update `modifySTRef'`.

- `not_contextualPreservation` (refuting Theorem 3): `WithFix` cannot distinguish a diverging function term from a lambda that always diverges on application. The public `WithST` context `Strict.probe` distinguishes them by evaluating the function itself.
- `not_oldDefinability` (refuting Corollary 4): `Strict.strictSecond` has the old type `∀α. α → α → α` and evaluates its first argument before returning the second. No `WithFix` term behaves like it in every public `WithST` context.

You can check the safety conditions and the relationship between evaluations before and after erasure corresponding to [Moggi and Sabry (2001)](https://doi.org/10.1017/S0956796801004154) §6.4 separately from the three ETS propositions.

- `PureSafety` requires that instrumented evaluation of typed inputs never produces an error and that every ordinary evaluation preserves the result type without adding addresses to existing regions.
- `ExecutionSafety` requires that, given a typed term and store, instrumented evaluation never produces an error and every ST execution preserves existing cell types. Of the existing regions, only the active one can gain addresses. After execution, the store and that region's declarations must have identical address sets.
- `PureCompatibility` and `ExecutionCompatibility` require that whenever instrumented evaluation succeeds, erased evaluation allocates regions and addresses in the same order and returns the corresponding result. Conversely, each finite erased evaluation corresponds to an instrumented evaluation returning the same result or an instrumented error.
- `ErasureSafety` requires that after erasing a typed public term, no reachable configuration is both nonfinal and unable to step.

`WithST.extensions` preserves existing declarations and declares new locations with the content types recorded by instrumented evaluation. Region names are globally unique; addresses are unique within a region. As in Figure 6, erased reads and writes check only the address in the current store. Reference comparison uses both region name and address.

For example, the result of `runST (newSTRef () >>= λ_. pure ())` contains no reference. Even so, `()` is the only content type that can be declared at address 0 in the retired region. Applying a polymorphic computation to a type argument substitutes the same type into both the result and the allocation trace. If `modifySTRef'` merely forces a polymorphic update result, unapplied type variables remain in local declarations.

Both `WithFix` and `WithST` pass the ETS checks for progress, preservation and soundness. `WithST.erasureSafety` proves `ErasureSafety`. The other four propositions about instrumented evaluation remain unproved. Type safety guarantees neither termination nor agreement with GHC behavior including optimizations.

## Fixed parameters and hypotheses for guarantees

Define a language with a fixed environment as `L : G → ETS.Language`. The base language specifies how to combine the environment with API declarations.

For example, when different APIs declare answer types and operation types, use a sum to distinguish their keys. The following table supports separate lookups of `answer 3` and `opSig 3`. Since the arity `n` is part of the declaration payload, two declarations for the same operation cannot differ only in arity. `Ty E 0` is a type without type variables.

```lean
import Languages.SystemF.System
open Languages.SystemF

abbrev Key := Nat ⊕ Nat
def answer (t : Nat) : Key := .inl t
def opSig (t : Nat) : Key := .inr t

variable (E : Languages.SystemF.Syntax)
def Payload : Key → Type
  | .inl _ => Ty E 0
  | .inr _ => Σ n, (Fin n → Ty E 0) × Ty E 0

abbrev Table := (k : Key) → Option (Payload E k)
example (g : Table E) : Option (Ty E 0) := g (answer 3)
example (g : Table E) : Option (Σ n, (Fin n → Ty E 0) × Ty E 0) := g (opSig 3)
```

This example fixes a counter transition table and assumes that transitions never increase the value. When checking theorem types, `#check_language L` adds `L.PreservationReq` to all three theorems and `L.ProgressReq` to progress and soundness.

```lean
import Languages.Counter.System
import ExtensibleTypeSystem.Commands
open ETS Languages.Counter

def single (m : Extension) := counter [m]
def single.PreservationReq := Valid
def single.ProgressReq (_ : Extension) := True

theorem single.progress : Guarantees.progressGoal single PreservationReq ProgressReq :=
  fun m h _ => (certify [⟨m, h⟩]).1
theorem single.preservation : Guarantees.preservationGoal single PreservationReq :=
  fun m h => (certify [⟨m, h⟩]).2
theorem single.soundness : Guarantees.soundnessGoal single PreservationReq ProgressReq :=
  Guarantees.soundnessOf single PreservationReq ProgressReq progress preservation

#check_language single
```

To use a conditional theorem you must also establish its hypotheses for the environment in question. The three theorems alone do not imply the existence of an environment satisfying their hypotheses.

## System FC

For unextended `Languages.SystemFC.Base`, `Base.preservation` guarantees preservation at all evaluation judgments assuming a `WellFormed` global environment. `Base.progress` and `Base.soundness` additionally require the axiom constraints `GoodAxioms`.

By `Base.soundness`, any term reached by finitely many reductions from a term well typed in the empty local context retains the original type and is a value, a cast value or a term that can step. `Base.progressTypes` guarantees progress even in local contexts containing any number of type variables and nothing else. See also [the published rules and their interpretation here](docs/research/system-fc.md).

In the following example `#check_language` checks the three theorems. The `example` proves both hypotheses for the empty global environment and derives soundness.

```lean
import Languages.SystemFC.Safety
import ExtensibleTypeSystem.Commands
open Languages.SystemFC

#check_language Languages.SystemFC.Base
#print Base.progressInTypeContexts
#check Base.progressTypes
#check Base.consistent

example : ETS.Soundness (Base .empty) := by
  apply Base.soundness
  · simp [Base.PreservationReq, WellFormed, Parameter.empty]
  · simp [Base.ProgressReq, GoodAxioms, Parameter.empty]
```

## System FC + ST

`Languages.SystemFC.WithST` extends `Base` with `ST` and `STRef`. Recursive data types and `case` in `Base` can express general recursion. Unlike the System F model above, System FC retains type arguments and casts during evaluation.

Each `runST` starts a fresh region with an empty heap. The example below allocates a reference initialized to `()`, reads it back and returns `()`. The type abstraction `tabs .star` binds the state type variable `s`, and `lam` binds the reference.

### Writing a local computation

Use `WithST.source` for public terms, `WithST.Typed` to state that a term has a given type and `WithST.initial` to specify the initial evaluation configuration. `WithST.initial` pairs empty dynamic declarations with the term to evaluate. When `runST` finishes, the region's cell types remain in the declarations, but cell contents can no longer be read or written.

Pass `WithST` a global environment declaring the FC data types `Unit` and `Bool`. `.standard` declares only these two types. To add your own declarations, pass `WithPrelude` an environment retaining the type names and constructors of `Parameter.standard`. `caseUnit` and `caseBool` branch using FC's `case`.

Like GHC's `newSTRef @a @s`, `ST.newSTRef A s x` takes the content type before the state type. `ST.readSTRef s A r` and `ST.writeSTRef s A r x` take the state type before the content type.

```lean
import Languages.SystemFC.LocalState.Equivalence
import ExtensibleTypeSystem.Commands
open Languages.SystemFC

def localRead : Tm WithST.source 0 0 0 :=
  ST.runST unitTy (tabs .star (
    let s := tvar (E := WithST.source) (n := 1) 0
    let ref := ST.stref s unitTy
    ST.bindM s ref unitTy (ST.newSTRef unitTy s unitVal)
      (lam ref (ST.readSTRef s unitTy (var 0)))))

#check WithST.Typed .standard localRead unitTy
#check WithST.initial localRead
#print_guarantees WithST
#check WithST.preservationAtStart
#check WithST.soundness
#check WithST.theorem1
#check WithST.Erased.noninterference
#check WithST.Erased.replay
#check WithST.typed_replay
#check WithST.replay_under
#check WithST.supply_independent
#check WithST.run_pure_equiv
#check WithST.run_write_read_equiv
```

`#check WithST.Typed .standard localRead unitTy` checks that the typing expression is a proposition. It does not prove that `localRead` has type `unitTy`.

Following the `GHC.STRef` source definitions in GHC 9.8.4, `ST.readSTRef s A r` and `ST.writeSTRef s A r x` evaluate `r` by the time the action reaches weak head normal form. To defer matching until execution as in the distributed build, write `pure r >>= readSTRef` and `pure r >>= λp. writeSTRef p x`. Forcing the action itself with `modifySTRef'` makes the difference observable.

### Type safety and region isolation (Theorem 1)

`WithST.soundness` applies to every global environment satisfying `WithST.PreservationReq` (well-formedness) and `WithST.ProgressReq` (the `GoodAxioms` constraints). Its proof combines progress with `WithST.preservationAtStart`, which proves preservation at the initial mode. The “No proof” message from `#print_guarantees WithST` concerns the stronger `ETS.Preservation` proposition covering **all** modes.

Under the same assumptions, `WithST.theorem1` guarantees that every finite execution from a typed initial configuration preserves the result type and well-formedness of each heap and ends in a final form or a configuration that can step. Reads and writes target only cells allocated in the current region. Compared references belong to the same region. Retired region IDs never reenter execution.

### Noninterference and contextual equations (Theorem 2)

`WithST.Erased.noninterference` and `WithST.Erased.replay` show that until erased ordinary evaluation reaches a value, replacing suspended heaps still permits replay of a segment of the same length and trace. If both initial configurations are well typed, `WithST.typed_replay` gives corresponding typed executions. Their step counts may differ because erasure omits some steps. `WithST.replay_under` preserves step count and trace for typed segments that advance inside a specified hole.

By `WithST.supply_independent`, convergence of a typed closed public term is independent of the number of region IDs reserved initially. Under the same environment assumptions as Theorem 1, `WithST.run_pure_equiv` and `WithST.run_write_read_equiv` prove the following equations for closed public terms `u` and `v` of the same type. Here `≈` denotes `WithST.Contextual`: agreement on convergence in every typed public context returning unit. Contexts may contain `modifySTRef'`, and neither `u` nor `v` is assumed to converge.

```text
runST (pure u) ≈ u
runST (do r ← newSTRef u; writeSTRef r v; readSTRef r) ≈ v
```

These equations describe two specific local computations. They do not establish that adding `ST` preserves every contextual equivalence of `Base`.

## System FC + ST with delimited continuations

`Languages.SystemFC.Full` extends `WithST` with Prompt and Control. Supply a global environment declaring `Unit` and `Bool` as for `WithST`, together with a table of answer types. This example registers unit as the answer type for tag `3` alone.

```lean
import Languages.SystemFC.Composition
import ExtensibleTypeSystem.Commands
open Languages.SystemFC

def input : Full.Input :=
  (.standard, fun key => if key.index = 3 then some unitTy else none)
def program : Tm Full.source 0 0 0 := Prompt.delim .regular 3 unitTy unitVal

#check Full.Typed input program unitTy
#check Full.initial program
#print_guarantees Full
#print Full.PreservationReq
#print Full.ProgressReq
```

For `Full`, `#print_guarantees` reports “No proof” for progress, preservation and soundness. Capture of continuations across local stores or type abstractions remains under investigation.

## Research notes

- [Overall ETS design](docs/research/ets-design.md)
- [System F, general recursion and local state](docs/research/system-f-fix-st.md)
- [System FC](docs/research/system-fc.md)
