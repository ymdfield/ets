# Type safety proofs for left-linear System FC with roles and a GADT encoding

Survey date: December 24, 2026

This survey covers left-linear System FC with roles, supporting GADT encodings but excluding dependent types.
Among papers satisfying these criteria that give proofs of both preservation and progress for term reduction,
the latest we could verify from public sources was Breitner et al.,
[Safe zero-cost coercions for Haskell](https://doi.org/10.1017/S0956796816000150)
(Journal of Functional Programming 26, e15, published July 28, 2016).
Unless otherwise indicated, section, figure and theorem numbers refer to the [full JFP 2016 version](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf).
We adopt the JFP 2016 system with the [kind in `Co_ForAll`](#kind-in-co_forall) made explicit as `⋆`
and a [correction to the context](#proposed-correction-and-rationale) in `S_TAbsCong`.
A literal reading of the published reduction rules admits a counterexample to progress in Theorem 51.

## Comparison with the extended ICFP 2014 version

The 2016 paper revises and extends the [ICFP 2014 paper](https://doi.org/10.1145/2628136.2628141) (§1).
We compare it with the [extended 2014 version MS-CIS-14-07](https://richarde.dev/papers/2014/coercible/coercible-ext.pdf), which includes the proofs.
Both versions have three roles and bind GADT equality evidence in `case` branches.
In both, `Co_Nth` cannot decompose representational equality of newtypes.

| Topic | Extended 2014 version | 2016 version |
| --- | --- | --- |
| Coercion and role rules | Figures 4 and 6 | Figures 5 and 7 |
| Left-linearity and overlap conditions for type family axioms | Appendix D, conditions 1(b)(iv) and 1(e) | Appendix F.1, conditions 2(d) and 2(e), separate from well-formedness in Appendix B and used in the consistency proof |
| Evaluation of type abstractions | Appendices C.1 and C.3. `Λa:κ.e` is always a value. Substitute the type argument at type application. | Appendices A.1 and A.3. `Λa:κ.v` is a value. Reduction proceeds under type abstractions; `S_APush` moves a cast outward. |
| Preservation | Theorem 22. Reduction is not indexed by a context. | Theorem 34. Reduction is indexed by context `Γ`, which the push rules consult. |
| Scope of consistency and progress | Definition 24, Lemma 36 and Theorem 39. Empty context. | Definition 36, Lemma 48 and Theorem 51. Contexts containing only type variables are also allowed. |
| Correspondence of reductions before and after type erasure | No corresponding theorem | Appendix H, Theorems 67 and 69 |

For example, `Λa:⋆. (λf:a → a. f) (λx:a. x)` is a value in the 2014 version.
In the 2016 version it reduces in one step to `Λa:⋆. λx:a. x` without waiting for type application.
This distinction affects how far evaluation of the `∀s. ST s A` argument to `runST` proceeds before region creation.
Evaluation inside a type abstraction must be distinguished from rules executing `ST` state operations.

On the Haskell side, the 2014 paper explains `Coercible` through type class instances,
whereas the 2016 paper gives a dedicated solver for it as a representational equality constraint (§§5 and 7.2).
This permits decomposition of given `Coercible` constraints in more cases. FC's `Co_Nth` itself already appears in 2014.

### Kind in `Co_ForAll`

[§4.2](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf#page=15) notes that kind annotations on equalities are sometimes omitted.
We read the omitted kind in `Co_ForAll` in Figure 5 as `⋆` in both premise and conclusion.
`∼⋆ρ` denotes equality at kind `⋆` and role `ρ`. The bound variable's kind `κ` and the equality role `ρ` are arbitrary.

```text
          Γ, a:κ ⊢ γ : τ ∼⋆ρ σ
──────────────────────────────────────── Co_ForAll
Γ ⊢ ∀a:κ.γ : (∀a:κ.τ) ∼⋆ρ (∀a:κ.σ)
```

In notation that does not index judgments by the kind of the equality, write the premises as `Γ, a:κ ⊢ γ : τ ∼ρ σ`,
`Γ, a:κ ⊢ τ : ⋆` and `Γ, a:κ ⊢ σ : ⋆`. The latter two give both sides of the conclusion kind `⋆` by `Ty_ForAll` in Appendix A.2.

For example, if `a : ⋆ → ⋆`, then `Co_Refl` equates `a` with itself at kind `⋆ → ⋆`.
Without restricting the body's kind, `Co_ForAll` would equate `∀a:(⋆ → ⋆). a` with itself even though it has no kind.
By contrast, the body of `∀a:(⋆ → ⋆). a (∀b:⋆. b)` has kind `⋆`, so `Co_ForAll` applies under the same binder.

The extended 2014 version (§4.2) describes agreement of the two kinds as provable. [Appendix D.4 of the 2016 version](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf#page=56) states well-formedness and kind agreement as Lemmas 24 and 25.
We too treat these as metatheorems. The kind annotation above is our interpretation; we have not verified any correction by the authors.

### `S_TAbsCong` and progress in the 2016 version

In the [publisher's version, pp. 52–53](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FFB002A34C6B40EF150B5F357AA865DC/S0956796816000150a.pdf/safe-zero-cost-coercions-for-haskell.pdf#page=52),
`S_TAbsCong` uses the same context `Γ` for reduction in its premise and conclusion. In the `Tm_TAbs` case of Theorem 51, however,
the induction hypothesis gives progress of the body in `Γ, a:κ`. The following closed term exposes the difference.
Here `@a` denotes type application to a term.

```text
I = ∀b:⋆. b → b
i = Λb:⋆. λx:b. x
γ = sub ⟨I⟩                 : I ∼R I
t = Λa:⋆. (i ▷ γ) @a        : ∀a:⋆. a → a
```

Since `i` is a value, `i ▷ γ` is a cast value and cannot reduce on its own.
The sole candidate for reducing the type application in the body, `S_TPush`, requires a kinding judgment for type argument `a`.
The published rule passes down the empty outer context, so `∅ ⊢ a : ⋆` is not derivable.
The body is neither a value nor a cast value, and the outer `S_APush` cannot apply either.
Thus `t` satisfies none of the three alternatives in Theorem 51. In the 2014 version `t` is a value.

### Proposed correction and rationale

In the premise of `S_TAbsCong`, add the bound variable `a` to the body's context, as in the typing rule `Tm_TAbs`.
Take `a` fresh for `Γ`.

```text
       e ⟶[Γ, a:κ] e′
────────────────────────── S_TAbsCong
 Λa:κ.e ⟶[Γ] Λa:κ.e′
```

In the example above `a:⋆ ⊢ a : ⋆` holds, so `S_TPush` applies.
`γ@a` is the evidence obtained by instantiating `γ` at type `a`; both sides have type `a → a`.

```text
    Λa:⋆. ((i ▷ γ) @a)
⟶  Λa:⋆. ((i @a) ▷ (γ@a))                    S_TAbsCong, S_TPush
⟶  Λa:⋆. ((λx:a. x) ▷ (γ@a))                 S_TAbsCong, S_CastCong, S_TBeta
⟶  (Λa:⋆. λx:a. x) ▷ (∀a:⋆. (γ@a))           S_APush
```

The final term is a cast value of type `∀a:⋆. a → a`. For arbitrary type abstractions as well,
this correction aligns the contexts needed in the following two inductions.

- **Preservation (Theorem 34)**: From a derivation of `Γ ⊢ Λa:κ.e : ∀a:κ.τ` obtain `Γ, a:κ ⊢ e : τ`.
  Applying the induction hypothesis to the corrected rule's premise gives `Γ, a:κ ⊢ e′ : τ`.
  Then `Tm_TAbs` yields `Γ ⊢ Λa:κ.e′ : ∀a:κ.τ`.
- **Progress (Theorem 51)**: If `Γ` contains only type variables, so does `Γ, a:κ`.
  Consider the induction hypothesis for the body. If it is a value, the abstraction is a value; if it is a cast value, `S_APush` applies.
  If the body steps in `Γ, a:κ`, the corrected `S_TAbsCong` lets the abstraction step in `Γ`.

This survey proposes the correction. The arguments above are paper proofs of the relevant cases of both theorems;
we have not mechanized the proof for the entire corrected system.

### Conditions on syntax and declarations

Following footnote 4 of §4 and §4.2.4, always apply type families and axioms at saturation.
Fix the arity of each symbol so `F(τ̄)` and `F(γ̄)` take the same number of arguments.
If `F(τ̄)` has function kind, a further type application has syntax `F(τ̄) σ`.

We take `case` branches to be a sequence with no duplicate constructor names.
`Tm_Case` in Appendix A.2 requires exhaustiveness, but that alone would allow multiple branches
for the same constructor in `S_Iota` in Appendix A.3. Since determinism in Lemma 32 assumes no typing,
we require branch uniqueness in syntax and declaration-dependent exhaustiveness in typing.

We apply the per-parameter role assignment of §4.3 even to data types without constructors.
For `D : κ₁ → … → κₚ → ⋆`, the role sequence has length `p`. Figure 7's `Roles_Data` alone
does not determine this length in the absence of constructors. For newtypes, following Appendix F.1, condition 1(d),
use the arity of the defining axiom. Apply uniqueness in condition 1(c) to defining axioms
whose left sides have the same newtype head. Other axioms may still refer to that newtype on their right sides.

Take `Ω` in Figure 7 to be a partial function from in-scope type variables to roles.
`RTy_Var` checks the ordering of the registered and required roles.
`RTy_Phantom` requires no registration; `RTy_ForAll` assigns `N` to the newly bound variable.

## Encoding GADTs and left-linearity

The system distinguishes terms from types and gives coercions, the evidence of type equality, three roles:
nominal (N), representational (R) and phantom (P) (§4, Figures 4 and 5).
Data constructors take universal type variables, existential type variables, equality evidence and terms as arguments (§4.3, Appendix B, condition 3).

For example, consider the GADT `Equal` expressing nominal equality of two type indices.

```text
Original constructor type   Refl : ∀a:⋆. Equal a a
FC constructor type         Refl : ∀a:⋆. ∀b:⋆. (a ∼N b) ⇒ Equal a b
```

Both arguments of `Equal` have role N (Figure 7). To construct `Equal A A`,
supply reflexivity evidence for `A ∼N A`. Matching a value of `Equal A B` with `case`
binds `c : A ∼N B` in the `Refl` branch. For instance, given `x : A`,
the cast `x ▷ sub c` using `sub c : A ∼R B` has type `B` (§4.2.1, Appendix A.2).
`S_Iota` in Appendix A.3 substitutes the evidence supplied at construction into the branch.
For a cast constructor value as scrutinee, [`S_KPush`](#existential-type-variables-in-s_kpush) first converts equality evidence and term arguments.

**Left-linearity restricts the left sides of type family axioms.** The `Refl` above uses no type family axiom.
Condition 2(d) of Appendix F.1 requires each bound variable to occur exactly once
across the entire argument sequence of a type family axiom `F(p₁, …, pₙ) ∼N τ`.
For example, `F(a, b) ∼N Pair a a` is left-linear but `F(a, a) ∼N a` is not.
Condition 2(c) excludes type families from every left-hand pattern.
Condition 2(e) requires every substitution identifying the left sides of two axioms to identify their right sides as well.
Thus left-linearity alone does not imply consistency.

### Existential type variables in `S_KPush`

[Appendix A.3's `S_KPush`](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf#page=53)
uses the outer cast evidence `η : D τ̄ ∼R D τ̄′` to build the coercions required for each constructor argument.
The lifting expression in the rule specifies `nthⁱ η` for parameters `aᵢ` of the parent data type,
but does not say when to substitute actual type arguments `σⱼ` for existential type variables `bⱼ`.

Following [GHC 7.10.3's `CoreSubst.hs`](https://github.com/ghc/ghc/blob/ghc-7.10.3-release/compiler/coreSyn/CoreSubst.hs#L1387-L1397),
we map `bⱼ` to nominal reflexivity evidence `⟨σⱼ⟩ : σⱼ ∼N σⱼ`.
Use this mapping simultaneously with `aᵢ ↦ nthⁱ η` to lift both sides of equalities and the term argument types in the constructor declaration.

In the `S_KPush` premise for existing evidence `γ`, substitute type arguments into the entire equality proposition of the constructor declaration.
Substitution leaves `κ` and `ρ` in Figure 4's `τ ∼κρ σ` unchanged. Thus in addition to requiring `γ` to relate the substituted sides
at role `ρ`, we require both sides to have the declared kind `κ`.

Check typing premises in context `Γ` and apply the rules of [Appendix E.1](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf#page=57) in order from top to bottom.
For the `phantom` rule obtain the left and right substitutions from typing the entire input evidence sequence.
For a variable being replaced, if its corresponding evidence `γᵢ` can be typed at the required role, return `γᵢ`.
When `R` is required but that typing cannot be derived, the third rule returns `sub γᵢ` without separately requiring `γᵢ` to have role `N`.

For example, take `D : ⋆` and `K : ∀b:⋆. b → D`, with `D` as the type argument to `K`.
Lifting term argument type `b` at role `R` according to Appendix E.1 yields `sub ⟨D⟩`.
Replacing `b` with `D` first would invoke the type constant rule and yield `D()`.
Both witness `D ∼R D`, but the coercions in the reduct differ syntactically.

### Values after type erasure

The grammar of values in [Appendix H](https://richarde.dev/papers/2016/coercible-jfp/coercible-jfp.pdf#page=78) is
`w ::= λx.o | K ō`. Yet §4.5.1 explicitly calls `λ • .o` a value,
and the Appendix H erasure rules leave `•` at coercion application sites.
Thus `λ • .|e|` and `K •`, the erasures of the Appendix A.1 values `λc:φ.e` and `K γ`,
fall outside the published grammar of values. This conflicts with the contrapositive of Lemma 68:
the erasure of a value or a cast value is a value.

Our [definition of type erasure](../../Languages/SystemFC/Erasure.lean) uses `w ::= λx.o | λ • .o | K •̄ ō` for erased values.
Both `•̄` and `ō` may be empty, and all `•` arguments precede all term arguments.
This order matches the scrutinee of `E_Iota`. This is our proposed correction, not an erratum by the authors.

## Scope of the proofs

| JFP 2016 reference | Coverage |
| --- | --- |
| §4, Appendices A and B | Syntax, typing, reduction, global context well-formedness |
| Appendix E, Lemma 33 and Theorem 34 | Lifting equality evidence through types and preservation, without assuming consistency |
| Appendices F.1–F.2, Lemmas 42–44 | Local diamond property and confluence using preservation of left-hand pattern matching under nominal rewriting of type family arguments |
| Appendix F.2, Definitions 35 and 36, Lemmas 45–48 | Representationally equivalent value types have the same head in contexts containing only type variables |
| Appendix F.3, Lemmas 49 and 50, Theorem 51 | Canonical forms, value types and progress. Contexts allow type variables because reduction proceeds under type abstraction. |
| Appendix H, Theorems 67 and 69 | Reduction correspondence before and after type erasure |

Theorem 51 covers arbitrary contexts containing only type variables. It concludes that the term is a value, a cast value or capable of a reduction step.
Progress for evaluation starting in the empty context is a special case.
Equalities assumed locally in GADT branches cannot be carried into the global consistency claim.
The proof of Theorem 34 includes preservation under substitution of evidence by `S_Iota`.

## Application to ST and STRef

The public roles of both `ST s a` and `STRef s a` are `N, R`. `Co_TyConApp` builds
representational equality of the whole types from `s ∼N t` and `A ∼R B`. In the other direction `Co_Nth`
restricts the type constructor (§4.2.7). GHC 9.8.4 declares [STRef](https://github.com/ghc/ghc/blob/ghc-9.8.4-release/libraries/base/GHC/STRef.hs) with `data`,
so interpreting this declaration as an FC data type lets us extract both argument equalities from `STRef s A ∼R STRef t B`.
Since [ST](https://github.com/ghc/ghc/blob/ghc-9.8.4-release/libraries/base/GHC/ST.hs) is a `newtype`, the same decomposition rule does not apply.

Our [definition of ST](../../Languages/SystemFC/API/ST/Syntax.lean) registers `ST` among the extension type constants in `newtypeHeads`.
`Co_Nth` applies to `STRef` but not `ST`. The two projections derived from the internal representation of `ST` belong to runtime syntax.

The paper proves type safety for the underlying system. Once API constants and reduction rules are added,
canonical forms, type safety for configurations with stores, specification conformance and preservation of purity require separate proofs.

## Scope of the follow-up literature search

We tracked works citing the ICFP 2014 and JFP 2016 versions
in OpenAlex and searched authors' publication lists, dissertations and preprints.
The following three subsequent works address different proof obligations.

- [CFC (2017)](https://richarde.dev/papers/2017/partiality/partiality-extended.pdf) and [FCₘ (2019)](https://simon.peytonjones.org/assets/pdfs/higher-order-type.pdf) address preservation and progress, but neither distinguishes roles in the type equality of Figure 5 (Appendices A.8–A.10 and §4.5, respectively).
- [SymFC (2026)](https://arxiv.org/abs/2611.07916v2) states soundness of symbolic execution in Theorem 3.2 and preservation for an embedding transformation in Theorem 4.1. The consistency proof of Theorem 4.2 allows repeated variables on axiom left sides (Appendix B). These are not proofs of preservation and progress for term reduction in left-linear System FC.
