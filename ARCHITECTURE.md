# ETS module guide

## General-purpose libraries

Start with [ExtensibleTypeSystem](ExtensibleTypeSystem.lean), or import just [Core](ExtensibleTypeSystem/Core.lean).

- [IndexedContainer](ExtensibleTypeSystem/Core/IndexedContainer.lean): `IC`, `Tree`, `Derives`
- [ReductionSemantics](ExtensibleTypeSystem/Core/ReductionSemantics.lean): Evaluation contexts, dynamics, single steps and finite executions, `step_iff`
- [Language](ExtensibleTypeSystem/Core/Language.lean): Connecting static judgments to configurations
- [Safety](ExtensibleTypeSystem/Core/Safety.lean): Statements and general theorems for progress, preservation and soundness
- [Container](ExtensibleTypeSystem/Libraries/Container.lean): Empty rules, rules without premises, position-dependent premises, sums and injection paths
- [Binding](ExtensibleTypeSystem/Libraries/Binding.lean): Appending to environments with `snoc`, scoped syntax, renaming, weakening, simultaneous substitution, identity and composition laws
- [Scoped](ExtensibleTypeSystem/Libraries/Scoped.lean): Scopes by category, syntax signatures and injection paths, identity and composition laws for environment operations, syntax extension
- [Visibility](ExtensibleTypeSystem/Libraries/Visibility.lean): Scopes from a variable visibility relation, six laws for renaming and simultaneous substitution
- [TwoLevel](ExtensibleTypeSystem/Libraries/TwoLevel.lean): Six laws for renaming and simultaneous substitution in two-level type and term syntax, commutation with syntax extension
- [Mode](ExtensibleTypeSystem/Libraries/Mode.lean): Semantic components `Fragment`, embedding evaluation judgments, evaluation context `Segments`, convergence and cycles, root observations `Dynamics.traces` and finite sequences `Dynamics.Segment`
- [Composition](ExtensibleTypeSystem/Libraries/Composition.lean): Induction and inversion for mixed derivations, progress for eliminators, composing preservation for root rules and frames, propositions for language families
- [Diamond](ExtensibleTypeSystem/Libraries/Diamond.lean): Confluence of the transitive closure from the local diamond property
- [Noninterference](ExtensibleTypeSystem/Libraries/Noninterference.lean): Noninterference of traced evaluation segments shared by System F and System FC
- [Simulation](ExtensibleTypeSystem/Libraries/Simulation.lean): One-step simulation preserving the ID correspondence, preservation and reflection of convergence
- [Fresh](ExtensibleTypeSystem/Libraries/Fresh.lean): Partial bijections on IDs issued in generation order
- [Projection](ExtensibleTypeSystem/Libraries/Projection.lean): Projection to deterministic evaluation, reconstruction of finite sequences, convergence correspondence

## Separately imported modules

- [Commands](ExtensibleTypeSystem/Commands.lean): Displaying definitions and checking propositions and axiom dependencies

## User-defined languages and proofs

Start with [Languages](Languages.lean).

- [STLC/System](Languages/STLC/System.lean): Syntax, typing and call-by-name evaluation of the simply typed lambda calculus, unextended `Languages.STLC.Base`
- [STLC/Substitution](Languages/STLC/Substitution.lean): Induction on typing derivations, renaming and term substitution lemmas
- [STLC/Safety](Languages/STLC/Safety.lean): Proof obligations for STLC extensions, proofs for base rules, soundness of `Languages.STLC.Base`
- [Counter/System](Languages/Counter/System.lean): Bounded counter and proof composition theorem
- [Counter/Examples](Languages/Counter/Examples.lean): API declarations, a step under a context, a counterexample to preservation

### System F

- [System](Languages/SystemF/System.lean): Syntax, typing, call-by-name evaluation, `Base`
- [Substitution](Languages/SystemF/Substitution.lean): Induction on typing derivations, renaming, simultaneous type and term substitution
- [Erasure](Languages/SystemF/Erasure.lean): Syntax, substitution and evaluation in the target of type erasure
- [API/Fix](Languages/SystemF/API/Fix.lean), [Composition](Languages/SystemF/Composition.lean): Polymorphic fixed point, composition of `WithFix` and `WithST`
- [API/ST/Syntax](Languages/SystemF/API/ST/Syntax.lean), [Store](Languages/SystemF/API/ST/Store.lean): Public ST and STRef operations, runtime syntax, store and reference typing
- [API/ST/Erasure](Languages/SystemF/API/ST/Erasure.lean), [Dynamics](Languages/SystemF/API/ST/Dynamics.lean), [Instrumented](Languages/SystemF/API/ST/Instrumented.lean): Type erasure, ordinary evaluation and ST execution, instrumented evaluation

#### Type safety and isolation (Theorem 1)

- [Safety/Base](Languages/SystemF/Safety/Base.lean), [Fix](Languages/SystemF/Safety/Fix.lean): Progress, preservation and soundness for base rules and the polymorphic fixed point
- [Issued](Languages/SystemF/Safety/Issued.lean), [Demand](Languages/SystemF/Safety/Demand.lean): Region ID bounds, step uniqueness, evaluation demand trees
- [Store](Languages/SystemF/Safety/Store.lean), [Value](Languages/SystemF/Safety/Value.lean): Store operations, guarantees for type erasure and instrumented evaluation, value instantiation
- [Progress](Languages/SystemF/Safety/Progress.lean): Type safety of `WithST` and isolation of reads and writes in finite executions
- [Restore](Languages/SystemF/Safety/Restore.lean), [Stuck](Languages/SystemF/Safety/Stuck.lean): Reconstructing instrumented derivations from final and stuck configurations

#### Observations and local computations (Theorem 2)

- [Observation/Context](Languages/SystemF/Observation/Context.lean): Contextual equivalence in both languages, substitution into observation contexts, statements of Theorem 3 and Corollary 4
- [Observation/Fix](Languages/SystemF/Observation/Fix.lean), [Unit](Languages/SystemF/Observation/Unit.lean): Determinism of `WithFix`, closing substitutions and β-reduction, unit observations and convergence after type erasure
- [LocalState/Operations](Languages/SystemF/LocalState/Operations.lean), [Noninterference](Languages/SystemF/LocalState/Noninterference.lean): Typing public operations, evaluation sequences of local computations, noninterference
- [RegionRelation](Languages/SystemF/LocalState/RegionRelation.lean), [RegionStep](Languages/SystemF/LocalState/RegionStep.lean): Region ID correspondence, preservation under substitution and evaluation steps
- [Equivalence](Languages/SystemF/LocalState/Equivalence.lean), [Laws](Languages/SystemF/LocalState/Laws.lean): Independence of the initial region ID and two contextual equivalences

#### Theorem 3 and Corollary 4 with and without strict updates

- [Counterexample/Head](Languages/SystemF/Counterexample/Head.lean), [Strict](Languages/SystemF/Counterexample/Strict.lean): Contextually equivalent old-language terms and a counterexample to Theorem 3 distinguishing them by strict update
- [OldDemand](Languages/SystemF/Counterexample/OldDemand.lean), [Definability](Languages/SystemF/Counterexample/Definability.lean): Restrictions on argument demand in old terms and a counterexample to Corollary 4
- [Observation/NoStrict](Languages/SystemF/Observation/NoStrict.lean), [Preservation](Languages/SystemF/Observation/Preservation.lean): Terms and observation contexts without strict updates, reduction of Theorem 3 to Corollary 4
- [Backtranslation/Adequacy](Languages/SystemF/Backtranslation/Adequacy.lean): Agreement on convergence across back-translation, proofs of Corollary 4 and Theorem 3 without strict updates

#### Back-translation and evaluation correspondence

`Backtranslation` contains the translation and shared lemmas at its top level. Subdirectories organize proofs of evaluation correspondence by subject.

- [Types](Languages/SystemF/Backtranslation/Types.lean), [Terms](Languages/SystemF/Backtranslation/Terms.lean): Type and term back-translation, derivation of Corollary 4 from agreement on convergence at unit type
- [Operations](Languages/SystemF/Backtranslation/Operations.lean), [Handler](Languages/SystemF/Backtranslation/Handler.lean): Back-translation and typing of public operations and `runST`
- [Prefix](Languages/SystemF/Backtranslation/Prefix.lean), [Numbers](Languages/SystemF/Backtranslation/Numbers.lean), [Primitives](Languages/SystemF/Backtranslation/Primitives.lean): Finite prefixes, Church numerals and reference comparison, head reduction of operations
- History replay: [Replay/Origin](Languages/SystemF/Backtranslation/Replay/Origin.lean), [Search](Languages/SystemF/Backtranslation/Replay/Search.lean), [Execution](Languages/SystemF/Backtranslation/Replay/Execution.lean), [Trace](Languages/SystemF/Backtranslation/Replay/Trace.lean)
- Correspondence between reference occurrences and local heaps: [Heap/Layout](Languages/SystemF/Backtranslation/Heap/Layout.lean), [Cells](Languages/SystemF/Backtranslation/Heap/Cells.lean), [Birth](Languages/SystemF/Backtranslation/Heap/Birth.lean), [History](Languages/SystemF/Backtranslation/Heap/History.lean), [Actions](Languages/SystemF/Backtranslation/Heap/Actions.lean)
- Ordinary evaluation: [Eval/Demand](Languages/SystemF/Backtranslation/Eval/Demand.lean), [Outcome](Languages/SystemF/Backtranslation/Eval/Outcome.lean), [Inspect](Languages/SystemF/Backtranslation/Eval/Inspect.lean), [Ordinary](Languages/SystemF/Backtranslation/Eval/Ordinary.lean)
- ST execution and nested `runST`: [Exec/Stack](Languages/SystemF/Backtranslation/Exec/Stack.lean), [Event](Languages/SystemF/Backtranslation/Exec/Event.lean), [Phase](Languages/SystemF/Backtranslation/Exec/Phase.lean), [Run](Languages/SystemF/Backtranslation/Exec/Run.lean)

### System FC

- [System](Languages/SystemFC/System.lean): `Base`, three propositions per global environment, progress in contexts with type variables
- [Syntax](Languages/SystemFC/Syntax.lean): Syntax, scopes for seven categories, renaming, simultaneous substitution
- [Environment](Languages/SystemFC/Environment.lean): Local contexts, constructor declarations, global environments, tables of additional declarations, branch contexts
- [Prelude](Languages/SystemFC/Prelude.lean): Data declarations for `Unit` and `Bool`, constructors, branches, global environments with standard declarations
- [Static](Languages/SystemFC/Static.lean): Judgments, static rule arguments and side conditions, premises and conclusions
- [Axioms](Languages/SystemFC/Axioms.lean): Global environment well-formedness and axiom constraints
- [Lifting](Languages/SystemFC/Lifting.lean): Coercion lifting and premises of `S_KPush`
- [Dynamics](Languages/SystemFC/Dynamics.lean): Evaluation judgments, final forms, frames, root rules
- [Consistency](Languages/SystemFC/Consistency.lean): Value types, consistency, parallel type rewriting and common reducts
- [Erasure](Languages/SystemFC/Erasure.lean): Type erasure and the erased language

#### Soundness of `Base`

- [Safety](Languages/SystemFC/Safety.lean): Theorem 34 `preservation`, Theorem 51 `progressTypes`, `progress` and `soundness` at the initial judgment
- [Canonical](Languages/SystemFC/Safety/Canonical.lean), [Progress](Languages/SystemFC/Safety/Progress.lean): Canonical forms and value types of Lemmas 49 and 50, progress in type-variable-only contexts

##### `Typing`: Type formation and typing

- [Inversion](Languages/SystemFC/Safety/Typing/Inversion.lean): Inversion of term typing
- [Formation](Languages/SystemFC/Safety/Typing/Formation.lean): Introduction rules for terms and equality evidence
- [Types](Languages/SystemFC/Safety/Typing/Types.lean): Type induction, simultaneous substitution, injectivity of type application sequences
- [Kinding](Languages/SystemFC/Safety/Typing/Kinding.lean): Context well-formedness, kind uniqueness, weakening and substitution
- [Regularity](Languages/SystemFC/Safety/Typing/Regularity.lean): Well-formedness of types of evidence and terms

##### `Rewriting`: Type rewriting and consistency

- [Rewrite](Languages/SystemFC/Safety/Rewriting/Rewrite.lean), [Patterns](Languages/SystemFC/Safety/Rewriting/Patterns.lean): Type rewriting, preservation of value type heads, left-linear patterns
- [Diamond](Languages/SystemFC/Safety/Rewriting/Diamond.lean): Local diamond property and confluence in Lemmas 43 and 44
- [Completeness](Languages/SystemFC/Safety/Rewriting/Completeness.lean): Completeness of type rewriting in Lemmas 47 and 48 and `Base.consistent`

##### `Preservation`: Type uniqueness and preservation for casts

- [Uniqueness](Languages/SystemFC/Safety/Preservation/Uniqueness.lean): Uniqueness of evidence and term types
- [Casts](Languages/SystemFC/Safety/Preservation/Casts.lean): Preservation for frames and cast reduction rules, composition from root reductions to all evaluation judgments

##### `Substitution`: Binding and substitution

- [Binding](Languages/SystemFC/Safety/Substitution/Binding.lean), [Evidence](Languages/SystemFC/Safety/Substitution/Evidence.lean): Simultaneous substitution under binders and evidence typing
- [Telescope](Languages/SystemFC/Safety/Substitution/Telescope.lean), [Terms](Languages/SystemFC/Safety/Substitution/Terms.lean): Branch contexts, simultaneous term substitution, preservation for three kinds of β-reduction

##### `Constructors`: Constructors and casts

- [Constructor](Languages/SystemFC/Safety/Constructors/Constructor.lean), [Iota](Languages/SystemFC/Safety/Constructors/Iota.lean): Partial and saturated constructor applications, preservation for `S_Iota`
- [LiftUnique](Languages/SystemFC/Safety/Constructors/LiftUnique.lean), [Lift](Languages/SystemFC/Safety/Constructors/Lift.lean): Uniqueness, existence and typing of lifting
- [KPush](Languages/SystemFC/Safety/Constructors/KPush.lean): Existence of `S_KPush` reducts and preservation

#### System FC extensions

- [Composition](Languages/SystemFC/Composition.lean): Public syntax of `WithST` and `Full`, global declarations and initial configurations, guarantee hypotheses and statements
- [ST/Syntax](Languages/SystemFC/API/ST/Syntax.lean): Types and roles of public operations, region and location lifetimes
- [ST/Store](Languages/SystemFC/API/ST/Store.lean), [ST/Dynamics](Languages/SystemFC/API/ST/Dynamics.lean): Dynamic declarations and store typing, evaluation stacks, region issuance and execution rules
- [Prompt](Languages/SystemFC/API/Prompt.lean), [Control](Languages/SystemFC/API/Control.lean): Declaring and referencing answer types, delimiters, continuation capture

#### Proofs for System FC + ST

- [Safety](Languages/SystemFC/LocalState/Safety.lean): Theorem 1, soundness at the initial judgment and region isolation
- [Equivalence](Languages/SystemFC/LocalState/Equivalence.lean): Theorem 2, two equations for local computations in typed public contexts

##### `Typing`: Composed static judgments

- [Static](Languages/SystemFC/LocalState/Typing/Static.lean): Composed static judgments, final judgments and configuration typing
- [Kinding](Languages/SystemFC/LocalState/Typing/Kinding.lean): Uniqueness of store declarations and type substitution preserving region names
- [Inversion](Languages/SystemFC/LocalState/Typing/Inversion.lean): Inversion of ST typing and typing of individual cells
- [Primitives](Languages/SystemFC/LocalState/Typing/Primitives.lean): Instantiation and inversion of public operation type schemes
- [Formation](Languages/SystemFC/LocalState/Typing/Formation.lean): Type formation in contexts with stores and equality of state arguments
- [Regularity](Languages/SystemFC/LocalState/Typing/Regularity.lean): Type formation for public operations and regularity for equalities and terms
- [Uniqueness](Languages/SystemFC/LocalState/Typing/Uniqueness.lean): Uniqueness of evidence and term types including ST projections and execution judgments
- [Consistency](Languages/SystemFC/LocalState/Typing/Consistency.lean): ST equality evidence and agreement of region names

##### `Regions`: Evaluation positions and region isolation

- [World](Languages/SystemFC/LocalState/Regions/World.lean): Monotonicity and non-reissuance of region IDs in typed reduction sequences
- [Access](Languages/SystemFC/LocalState/Regions/Access.lean): Read and write syntax, replay of typed evaluation segments
- [Focus](Languages/SystemFC/LocalState/Regions/Focus.lean): Correspondence between regions at evaluation positions and dynamic declarations
- [Path](Languages/SystemFC/LocalState/Regions/Path.lean): Typing and representational equality to the current region along arbitrary evaluation paths
- [Isolation](Languages/SystemFC/LocalState/Regions/Isolation.lean): Regions and addresses of reads and writes, region agreement for compared locations

##### `Store`: Store-preserving substitution and heap operations

- [Evidence](Languages/SystemFC/LocalState/Store/Evidence.lean): Simultaneous substitution of equality evidence and transport to empty stores
- [Stores](Languages/SystemFC/LocalState/Store/Stores.lean): Store declaration correspondence under binders, adding regions and cells
- [Plain](Languages/SystemFC/LocalState/Store/Plain.lean): Weakening preserving agreement of dynamic declarations with location type annotations
- [Substitution](Languages/SystemFC/LocalState/Store/Substitution.lean): Simultaneous term substitution with corresponding store declarations
- [Beta](Languages/SystemFC/LocalState/Store/Beta.lean): Preservation for three β-reductions and constructor branch reduction
- [Operations](Languages/SystemFC/LocalState/Store/Operations.lean): Introduction of public operations and typing after expanding writes and updates
- [Heap](Languages/SystemFC/LocalState/Store/Heap.lean): Preservation for region entry and heap operations

##### `Lifetime`: Region exit and declaration visibility

- [Retire](Languages/SystemFC/LocalState/Lifetime/Retire.lean): Commutation of region exit replacement with type substitution
- [RetireEnv](Languages/SystemFC/LocalState/Lifetime/RetireEnv.lean): Removing region declarations and invariance of outer types
- [RetireEvidence](Languages/SystemFC/LocalState/Lifetime/RetireEvidence.lean): Transport of type formation and equality evidence after region exit
- [Exit](Languages/SystemFC/LocalState/Lifetime/Exit.lean): Preservation for returned terms at region exit
- [Scope](Languages/SystemFC/LocalState/Lifetime/Scope.lean): Contexts for checking dynamic declarations and visible type variables
- [Finish](Languages/SystemFC/LocalState/Lifetime/Finish.lean): Matching dynamic declarations to locations after region exit
- [Return](Languages/SystemFC/LocalState/Lifetime/Return.lean): Type annotations of returned locations under binders
- [Outer](Languages/SystemFC/LocalState/Lifetime/Outer.lean): Invariance of terms and evidence outside the exiting region
- [Visibility](Languages/SystemFC/LocalState/Lifetime/Visibility.lean): Declaration visibility at region entry and completion of `seq`

##### `Stack`: Evaluation stacks and binders

- [PlainSubst](Languages/SystemFC/LocalState/Stack/PlainSubst.lean): Conditions on simultaneous substitution relative to dynamic declarations
- [Specialize](Languages/SystemFC/LocalState/Stack/Specialize.lean): Commutation of location matching at type application with weakening
- [SpecializeScope](Languages/SystemFC/LocalState/Stack/SpecializeScope.lean): Substitution within type abstraction sequences and well-formedness of declarations
- [EvalStack](Languages/SystemFC/LocalState/Stack/EvalStack.lean): Inversion of ordinary evaluation stacks
- [MatchStack](Languages/SystemFC/LocalState/Stack/MatchStack.lean): Matching positions of reference arguments and function application
- [ExecStack](Languages/SystemFC/LocalState/Stack/ExecStack.lean): Overlap of ordinary evaluation and execution frames
- [ValueStack](Languages/SystemFC/LocalState/Stack/ValueStack.lean): Type abstraction sequences of values and stacks after type application or sealing
- [Endpoints](Languages/SystemFC/LocalState/Stack/Endpoints.lean): Issuance of region names at both endpoints of equalities

##### `Preservation`: Preservation for root reductions and frames

- [ExecRoot](Languages/SystemFC/LocalState/Preservation/ExecRoot.lean): Execution judgment roots and stack preservation at allocation
- [Change](Languages/SystemFC/LocalState/Preservation/Change.lean): World changes and outer typed frames
- [EvalRoot](Languages/SystemFC/LocalState/Preservation/EvalRoot.lean): Preservation for ST root rules in ordinary evaluation
- [LiftPlain](Languages/SystemFC/LocalState/Preservation/LiftPlain.lean): Moving constructor casts and region names in evidence
- [FCRoot](Languages/SystemFC/LocalState/Preservation/FCRoot.lean): Preservation for composed FC root reductions
- [Overlap](Languages/SystemFC/LocalState/Preservation/Overlap.lean): Competing paths in reference matching, execution judgments and ordinary evaluation
- [Ordinary](Languages/SystemFC/LocalState/Preservation/Ordinary.lean): Execution paths inside casts and preservation for all root rules
- [Frames](Languages/SystemFC/LocalState/Preservation/Frames.lean): FC evaluation frames, reconstruction of regions and continuations
- [AtStart](Languages/SystemFC/LocalState/Preservation/AtStart.lean): One-step preservation at the initial judgment

##### `Progress`: Canonical forms and progress

- [Canonical](Languages/SystemFC/LocalState/Progress/Canonical.lean): Canonical forms of values including constructor sequences, public operations and locations
- [ValueHead](Languages/SystemFC/LocalState/Progress/ValueHead.lean): Recovering value types before casts
- [Measure](Languages/SystemFC/LocalState/Progress/Measure.lean): Induction measure for progress of ordinary evaluation and execution
- [Application](Languages/SystemFC/LocalState/Progress/Application.lean): Progress for term application to functions and public operations
- [Eval](Languages/SystemFC/LocalState/Progress/Eval.lean): Induction step for ordinary evaluation progress
- [Exec](Languages/SystemFC/LocalState/Progress/Exec.lean): Progress for execution and initial judgments

##### `Erased`: Erased evaluation and noninterference

- [Erasure](Languages/SystemFC/LocalState/Erased/Erasure.lean): Erasure of terms with ST and term substitution
- [Dynamics](Languages/SystemFC/LocalState/Erased/Dynamics.lean): Erased ordinary evaluation and action execution
- [Binding](Languages/SystemFC/LocalState/Erased/Binding.lean): Commutation of erasure with simultaneous substitution, constructor sequences and region exit
- [Noninterference](Languages/SystemFC/LocalState/Erased/Noninterference.lean): Suspended heaps and replay of evaluation segments

##### `Simulation`: Region correspondence and local computations

- [RegionRelation](Languages/SystemFC/LocalState/Simulation/RegionRelation.lean): Local computations, region correspondence and parallel substitution
- [RegionStep](Languages/SystemFC/LocalState/Simulation/RegionStep.lean): One-step simulation after erasure
- [Reflection](Languages/SystemFC/LocalState/Simulation/Reflection.lean): Reflection of values and steps for irreducible terms
- [Laws](Languages/SystemFC/LocalState/Simulation/Laws.lean): Independence of initial IDs after erasure and contextual equations for local computations

##### `Projection`: Projecting typed evaluation

- [Cost](Languages/SystemFC/LocalState/Projection/Cost.lean): Termination measure for administrative steps and cast movement
- [Roots](Languages/SystemFC/LocalState/Projection/Roots.lean): Erasures of typed final forms and root reductions
- [Step](Languages/SystemFC/LocalState/Projection/Step.lean): Projecting a step from a typed initial configuration

##### `Observation`: Public contexts and reconstruction of evaluation segments

- [Public](Languages/SystemFC/LocalState/Observation/Public.lean): Two local computations in public syntax and erasure after closed term substitution
- [PublicTyping](Languages/SystemFC/LocalState/Observation/PublicTyping.lean): Initial worlds and typing of public terms and observation contexts
- [Convergence](Languages/SystemFC/LocalState/Observation/Convergence.lean): Reconstructing finite prefixes, convergence correspondence, independence of reserved IDs
- [Replay](Languages/SystemFC/LocalState/Observation/Replay.lean): Theorem 2, heap replacement and reconstruction of typed segments

## Checks

- [Checks](Checks.lean): Entry point for `lake test` and guarantee checks
- [Checks/Binding](Checks/Binding.lean): Free and bound variables under binders
- [Checks/Composition](Checks/Composition.lean): Composition order of dependent APIs, deduplication and mixed derivations
