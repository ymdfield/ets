# ETS design overview

**ETS has four parts: indexed containers generalize inductive structures, reduction semantics defines the dynamics, `typingJudgment` connects statics and dynamics, and the metatheory is defined in terms of these three parts.**

ICs serve three purposes: syntax rules, static inference rules and final-form rules. The base language defines how to compose them.

# 1. Organization

```text
ExtensibleTypeSystem
│
├── Core
│   ├── IndexedContainer
│   │   ├── IC
│   │   ├── Tree
│   │   └── Derives
│   │
│   ├── ReductionSemantics
│   │   ├── Ctx
│   │   ├── plug
│   │   ├── Dynamics
│   │   ├── Final
│   │   ├── Step
│   │   ├── Steps
│   │   └── CanProgress
│   │
│   ├── Language
│   │   ├── Language
│   │   └── OK
│   │
│   └── Safety
│       ├── ProgressAt
│       ├── PreservationAt
│       ├── SoundnessAt
│       ├── Progress
│       ├── Preservation
│       └── Soundness
│
├── Libraries
│   ├── Container
│   ├── Binding
│   ├── Scoped
│   ├── Visibility
│   ├── TwoLevel
│   ├── Mode
│   └── Composition
│
└── Commands
```

Each layer has the following responsibilities.

| Layer | Responsibilities |
|---|---|
| Core | General mathematical definitions and system-independent theorems |
| Libraries | Reusable constructions such as functor composition, binding and substitution |
| Commands | Displaying languages, checking theorem types and axiom dependencies |
| Base language | Defining a concrete language parameterized by an extension |
| API | Additional definitions passed as an extension parameter |
| User | Selecting and composing APIs and proving properties |

Languages, APIs, composition functions and theorems are ordinary Lean declarations. Notation applies to subexpressions. For example, `R ⊕ᵢ S` denotes `IC.sum R S`, and either operand alone can be replaced by an arbitrary Lean expression. Checking commands read existing language and theorem declarations.

# 2. Indexed Container

## 2.1 IC

```lean
structure IC (I : Type) where
  Shape : I → Type
  Pos : {i : I} → Shape i → Type
  next : {i : I} → (s : Shape i) → Pos s → I
```

Mathematically, these data represent the following endofunctor:

```text
F : (I → Type) → (I → Type)

F(X)(i) = Σ s : Shape(i),
            Π p : Pos(s), X(next(s,p))
```

| Field | Meaning |
|---|---|
| `I` | Index type |
| `Shape i` | A single layer at index `i` |
| `Pos s` | Positions of recursive children |
| `next s p` | Required index of the child at that position |

## 2.2 Tree

`Tree` constructs inductive data types such as syntax.

```lean
inductive Tree {I : Type}
    (R : IC I) : I → Type where

  | node {i}
      (s : R.Shape i)
      (child : ∀ p : R.Pos s,
        Tree R (R.next s p)) :
      Tree R i
```

In mathematical notation:

```text
Tree R = μX. Fᵣ(X)
```

Here μ denotes the least fixed point.

## 2.3 Derives

`Derives` constructs an inductive predicate from inference rules.

```lean
inductive Derives {I : Type}
    (R : IC I) : I → Prop where

  | apply {i}
      (s : R.Shape i)
      (prem : ∀ p : R.Pos s,
        Derives R (R.next s p)) :
      Derives R i
```

The corresponding operator on predicates is:

```text
Φᵣ(P)(i) =
  ∃ s : Shape(i),
    ∀ p : Pos(s), P(next(s,p))
```

The existential selects a rule and the universal ranges over its premises.

`Derives R` is the least fixed point of this operator.

## 2.4 Uses of ICs

| | Syntax | Static semantics | Final forms |
|---|---|---|---|
| Index | `Index` | `Judgment` | `Sigma Config` |
| Shape | Syntax constructor | Inference rule | Final-form rule |
| Pos | Subterm position | Premise position | Premise position |
| next | Subterm index | Premise judgment | Final-form judgment required as a premise |
| Interpretation | `Tree` | `Derives` | `Derives` |
| Result | `Type` | `Prop` | `Prop` |

All three use the same definition of IC.

# 3. Syntax

ETS uses **intrinsically scoped syntax**.

The base language defines indices representing syntactic categories and scopes.

System F indexes types by the number `n` of type variables and terms by the counts `n, m` of type and term variables. A base using `Binding.Signature` draws variables from the scope and specifies all other constructors in a signature. `ops ⊕ₛ E` sums the base and extension signatures.

```lean
abbrev Syntax := Signature (TwoLevel.scopes Unit)
abbrev Ty (E : Syntax) (n : Nat) := TwoLevel.Ty (ops ⊕ₛ E) (fun _ => n)
abbrev Tm (E : Syntax) (n m : Nat) := TwoLevel.Tm (ops ⊕ₛ E) (fun _ => n) m
```

`Signature.container` gives an IC for one syntax layer; `Signature.Term` takes its `Tree`. Making variables explicit, the initial algebra has the following form:

```text
Term(E) = μX. Var ⊕ (BaseOps(X) ⊕ E(X))
```

Typing is defined separately as static semantics, not included in syntax tree indices.

## 3.1 The Binding library

`Binding.Scopes` specifies scopes and variables per category and functions determining a child's category and scope from its position. `Signature.Action` specifies variable images and transport of environments to child positions. Given conditions on variables and environment transport, structural induction on trees yields the identity and composition laws.

`TwoLevel` provides six laws for renaming and simultaneous substitution for types and terms. `Visibility` provides them for arbitrary categories with a relation specifying visible variable sorts. Even when a child position binds several variables, new variables are appended without renumbering existing ones.

The base language must prove the typing substitution lemmas specific to its type system.

# 4. Static semantics

## 4.1 Judgment

The base language defines the data type of static judgments.

For example, STLC uses the following declaration:

```lean
inductive Judgment (E : Syntax) where
  | has {m : Nat} (Γ : Env E m) (e : Tm E m) (A : Ty E)
```

Here `has` represents a typing judgment.

A system with several judgments can include typing, kinding and other judgments in the same `Judgment` type.

A `Judgment` value represents a judgment without asserting whether it holds.

## 4.2 StaticRules

```lean
staticRules : IC Judgment
```

This IC represents a single layer of static inference rules.

For example, consider the rule

```text
Γ ⊢ f : A → B     Γ ⊢ x : A
─────────────────────────────
       Γ ⊢ f x : B
```

Its representation is

```text
Shape j    = rule arguments and evidence that the conclusion equals j
Pos        = Fin 2
next 0     = Γ ⊢ f : A → B
next 1     = Γ ⊢ x : A
```

`IC.collect typing` selects each rule's arguments, and `typing` specifies premises and conclusion with expressions such as `[Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B`.

## 4.3 Derivability

Use `Derives` from ETS:

```lean
Static := Derives staticRules
```

For example, the proposition

```lean
Derives staticRules (.has Γ e a)
```

asserts that the following judgment

```text
Γ ⊢ e : A
```

holds.

As with syntax, the base language extends static inference rules by composing one layer of rules before applying `Derives`.

# 5. Dynamic semantics

The dynamics use reduction semantics.

The base language supplies the following structure:

```lean
structure Dynamics where
  Mode : Type

  Config : Mode → Type

  Frame : Mode → Mode → Type

  fill :
    ∀ {i j}, Frame i j → Config i → Config j

  finalRules : IC (Sigma Config)

  root :
    ∀ i, Config i → Config i → Prop
```

## 5.1 Mode and Config

```lean
Mode : Type
Config : Mode → Type
```

- `Mode` specifies the kinds of evaluation judgments.
- `Config i` is the type of configurations handled by evaluation judgment `i`.

The base language may specify different configurations for each evaluation judgment.

## 5.2 Frame and fill

```lean
Frame : Mode → Mode → Type
```

`Frame i j` is a one-layer evaluation context with judgment `i` at the hole and `j` for the whole context.

```lean
fill :
  ∀ {i j}, Frame i j → Config i → Config j
```

`fill` takes a complete configuration and constructs the enclosing configuration.

For example, evaluation inside a type abstraction can use the frame

```lean
tabs :
  Frame (.eval (n+1) m) (.eval n m)
```

Here the hole has one additional type variable.

The base language determines how to construct the frames themselves.

## 5.3 Ctx

ETS builds evaluation contexts of arbitrary depth from single frames.

```lean
inductive Ctx
    (Frame : M → M → Type) :
    M → M → Type where

  | hole {i} :
      Ctx Frame i i

  | wrap {i j k} :
      Frame j k →
      Ctx Frame i j →
      Ctx Frame i k
```

The following recursion defines how to fill an evaluation context:

```text
plug hole c       = c
plug (wrap f E) c = fill f (plug E c)
```

`Ctx` takes `Frame` directly. Since it does not require all of `Dynamics`, a language may refer to evaluation contexts when defining root rules.

## 5.4 Final

```lean
finalRules : IC (Sigma Config)
```

`Sigma Config` denotes the dependent sum

```text
Σ i : Mode, Config i
```

of configurations indexed by mode.

ETS constructs an inductive predicate indexed by this sum:

```lean
def Final (i : D.Mode)
    (c : D.Config i) : Prop :=
  Derives D.finalRules ⟨i, c⟩
```

This gives a recursive, extensible definition of final forms.

## 5.5 Root

```lean
root :
  ∀ i, Config i → Config i → Prop
```

Root rules form a relation supplied by the base language.

No IC is needed because ETS need not provide a recursive extension mechanism for `root` itself.

The base language determines how root rules refer to final forms and evaluation contexts and how root rules compose with one another.

## 5.6 Step

ETS defines the closure of root rules under evaluation contexts.

```lean
inductive Step :
    ∀ i, D.Config i → D.Config i → Prop where

  | root {i c d} :
      D.root i c d →
      Step i c d

  | under {i j c d}
      (f : D.Frame i j) :
      Step i c d →
      Step j (D.fill f c) (D.fill f d)
```

In mathematical notation:

```text
  Rootᵢ(c,d)
─────────────
  Stepᵢ(c,d)


       Stepᵢ(c,d)
─────────────────────────
 Stepⱼ(fill f c, fill f d)
```

The first rule embeds root reductions; the second closes steps under a frame.

From this definition ETS can prove correspondence with standard reduction semantics:

```text
Stepⱼ(c,d)
  ⇔
∃ i E x y,
  Rootᵢ(x,y) ∧
  c = plug E x ∧
  d = plug E y
```

## 5.7 Steps

Finite transitions form the reflexive transitive closure of `Step`.

```lean
inductive Steps (i : D.Mode) :
    D.Config i → D.Config i → Prop where

  | refl {c} :
      Steps i c c

  | cons {c d e} :
      D.Step i c d →
      Steps i d e →
      Steps i c e
```

## 5.8 CanProgress

```lean
def CanProgress (i : D.Mode)
    (c : D.Config i) : Prop :=
  D.Final i c ∨ ∃ d, D.Step i c d
```

The configuration is final or admits a next step.

This definition does not require finality and reducibility to be mutually exclusive.

# 6. Language

`Language` connects static and dynamic semantics.

```lean
structure Language where

  Judgment : Type
  staticRules : IC Judgment

  dyn : Dynamics

  Spec : dyn.Mode → Type

  typingJudgment :
    ∀ i, dyn.Config i → Spec i → Judgment

  start : dyn.Mode
```

## 6.1 Spec

`Spec i` is the type of information preserved across transitions of evaluation judgment `i`.

For example, consider the typing judgment

```text
Γ ⊢ e : A
```

To preserve `Γ` and `A`, define

```lean
Spec n := Env n × Ty
```

so the specification pairs the environment with the type.

## 6.2 typingJudgment

```lean
typingJudgment :
  ∀ i, Config i → Spec i → Judgment
```

Given a configuration and the information to preserve, this field specifies the corresponding static judgment.

For example:

```lean
typingJudgment n e (Γ, a) :=
  .has Γ e a
```

This selects the typing judgment for the given term, environment and type.

## 6.3 OK

ETS defines what it means for typing to hold.

```lean
def OK (L : Language)
    (i : L.dyn.Mode)
    (c : L.dyn.Config i)
    (a : L.Spec i) : Prop :=
  Derives L.staticRules
    (L.typingJudgment i c a)
```

This connects the static semantics directly to the metatheory.

```text
Config i × Spec i
        │
        │ typingJudgment
        ▼
     Judgment
        │
        │ Derives staticRules
        ▼
       Prop
```

## 6.4 start

```lean
start : dyn.Mode
```

`start` is the evaluation judgment at which the language as a whole requires progress and soundness.

The base language specifies this judgment.

# 7. Metatheory

ETS defines the following propositions uniformly for all languages.

## 7.1 Propositions per evaluation judgment

### ProgressAt

```lean
def ProgressAt (i : L.dyn.Mode) : Prop :=
  ∀ c a,
    OK L i c a →
    L.dyn.CanProgress i c
```

### PreservationAt

```lean
def PreservationAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a,
    OK L i c a →
    L.dyn.Step i c d →
    OK L i d a
```

### SoundnessAt

```lean
def SoundnessAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a,
    OK L i c a →
    L.dyn.Steps i c d →
    OK L i d a ∧ L.dyn.CanProgress i d
```

## 7.2 Language-wide propositions

```lean
def Progress (L : Language) : Prop :=
  ProgressAt L L.start
```

```lean
def Preservation (L : Language) : Prop :=
  ∀ i, PreservationAt L i
```

```lean
def Soundness (L : Language) : Prop :=
  SoundnessAt L L.start
```

| Proposition | Scope of quantification |
|---|---|
| `Progress` | Initial judgment |
| `Preservation` | All evaluation judgments |
| `Soundness` | All configurations well typed at the initial judgment and all their finite transition sequences |

## 7.3 General theorems provided by ETS

```lean
theorem soundness_iff (i : L.dyn.Mode) :
    SoundnessAt L i ↔
      ProgressAt L i ∧ PreservationAt L i
```

```lean
theorem soundness_of
    (prog : Progress L)
    (pres : Preservation L) :
    Soundness L
```

At a fixed evaluation judgment, soundness is equivalent to the conjunction of progress and preservation.

For the language as a whole, the second theorem is a one-way implication because `Preservation` covers all evaluation judgments.

# 8. Composing base languages and APIs

```text
Base language
├── Index
├── Extension
├── One layer of base-specific syntax
├── Syntax functor accepting extensions
├── Syntax
├── Judgment
├── Base-specific static inference rules
├── Static rule functor accepting extensions
├── Mode
├── Config
├── Frame
├── fill
├── Final-form rule functor
├── root
├── Spec
├── typingJudgment
├── start
└── language : Extension → ETS.Language
```

The base language constructs concrete definitions for an extension parameter `E`.

Mathematically, the recursively extensible parts have the following structure:

```text
Syntax(E) = μX. BaseSyntax(X) ⊕ ExtSyntax(E,X)

Static(E) = μP. BaseStatic(E,P) ∪ ExtStatic(E,P)

Final(E)  = μP. BaseFinal(E,P) ∪ ExtFinal(E,P)
```

Since static and final-form rules refer to the extended syntax, even their base components depend on `E`.

In System F, `E` is the additional syntax signature and `extra : Component E` gives its semantics. The base supplies the following composition function:

```lean
def assemble (E : Syntax) (extra : Component E) : Language :=
  (host E ⊕ₗ extra).language (T := fun _ => Ty E 0) () (fun _ => Judgment.has Fin.elim0)
```

`Fragment.sum` composes one layer of rules. `Fragment.language` passes the composed static derivations to final-form rules and passes those derivations and final-form derivations to frames and root rules. Root rules refer to the composed frames. When transporting evaluation judgments with `Fragment.embed`, the evaluation contexts represented by `Segments` may pass through judgments of other components.

Given a fixed environment `g : G`, the base combines the environment and additional declarations and defines a language family `L : G → Language` with hypotheses `wf good : G → Prop`. `Guarantees.preservationGoal` states `∀ g, wf g → Preservation (L g)`; `progressGoal` and `soundnessGoal` additionally require `good g`. The choice of hypotheses and the existence of an environment satisfying them both require verification.

# 9. Scope of ETS guarantees

| Definition | Determined by |
|---|---|
| `IC`, `Tree`, `Derives` | ETS |
| `Ctx`, `plug` | ETS |
| `Step`, `Steps` | ETS |
| `OK` | ETS |
| `Progress`, `Preservation`, `Soundness` | ETS |
| Base-specific syntax and inference rules | Base language |
| How extensions are accepted | Base language |
| `Spec`, `typingJudgment`, `start` | Base language |
| Additional syntax and inference rules | API |
| Combination of APIs | User |
| Proof method for each proposition | Base language and user |

With this division of responsibilities, fixing the base language uniquely determines the proof obligation

```lean
ETS.Soundness (Languages.SystemF.assemble E extra)
```

for the given extension.

Human review must still verify that the base language author has correctly expressed the intended mathematical definitions. For example, the type of `typingJudgment` alone cannot guarantee that it selects the intended judgment.

Preservation of existing term behavior under extension, determinism, termination and preservation of contextual equivalence are separate propositions.

# 10. Verification status

The general core theorems have the following axiom dependencies in Lean 4.37.1:

```text
'ETS.Dynamics.step_iff' does not depend on any axioms
'ETS.soundness_iff' does not depend on any axioms
'ETS.soundness_of' does not depend on any axioms
```

| Theorem | Statement |
|---|---|
| `Dynamics.step_iff` | Inductive closure under frames is equivalent to reduction in evaluation contexts. |
| `soundness_iff` | At each evaluation judgment, soundness is equivalent to progress and preservation together. |
| `soundness_of` | Language-wide progress and preservation imply soundness. |

For STLC and System F, proofs derive progress and preservation from conditions on added components and establish soundness without extensions. The counter covers both composition under conditions on additional transitions and an extension that violates preservation. The [module guide](../../ARCHITECTURE.md) links to the definitions and proofs.

[System FC](system-fc.md) has three configurations: the base language `Base`, `WithST` adding ST and STRef, and `Full` adding delimited continuations as well. Only `Base` has Lean proofs of all three conditional theorems: progress, preservation and soundness.
