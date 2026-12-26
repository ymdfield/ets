# Type safety and purity of ST in System F + fix

We consider `Ffix`, call-by-name System F with general recursion, and `FST`, which adds `ST` and `STRef` to it.
We distinguish returning a result that contains references from using a returned reference to access the original heap.
We also distinguish isolation of local state from preservation of all pre-extension contextual equivalences.

| Proposition | Status of the paper proof |
| --- | --- |
| Preservation, progress and region isolation | §4. Covers all closed public terms. |
| Noninterference with outer heaps and two elimination laws for `runST` | §5. Holds in arbitrary public observation contexts. |
| Preservation of contextual equivalence in the old language | §§6–8. Covers arbitrary old types and public observation contexts. Replays reads using allocation-time continuations. |
| Reduction of closed extended-language terms of old type to old terms | §8.5. A separate consequence of the same back-translation. |

These are proofs on paper. In particular, we propose the replay-based back-translation in §§7–8 here and have not machine-checked it.

## 1. Syntax and typing

`α,s,a,b` denote type variables, `x` a term variable, `A,B,S` types and `e,m,p,k,r,u` terms.
We identify terms up to renaming of bound variables and use capture-avoiding substitution. `@` denotes type application. Term and type application associate to the left.

```text
Ffix   A ::= α | A → B | ∀α.A
       e ::= x | λx:A.e | e u | Λα.e | e @A | fix

FST    Extend A with ST S A | STRef S A
       Extend e with pure | bind | runST | newSTRef | readSTRef | writeSTRef

Unit ≔ ∀α.α → α           () ≔ Λα.λx:α.x
ΩA   ≔ fix @A (λx:A.x)
```

Write `Δ` for the type variable context and `Γ` for the finite map from term variables to types. Every type variable has kind `⋆`.
A type is well formed if it follows the grammar above and its free type variables belong to `Δ`. Type equality is α-equivalence.
`ST` and `STRef` are distinct abstract type constructors. They accept any well-formed types as arguments, including universal types.
The constant signature follows. Only the first line belongs to the signature of `Ffix`.

```text
fix        : ∀a. (a → a) → a
pure       : ∀s a. a → ST s a
bind       : ∀s a b. ST s a → (a → ST s b) → ST s b
runST      : ∀a. (∀s. ST s a) → a
newSTRef   : ∀s a. a → ST s (STRef s a)
readSTRef  : ∀s a. STRef s a → ST s a
writeSTRef : ∀s a. STRef s a → a → ST s Unit
```

The rules for `Δ;Γ ⊢ e : A` follow. All contexts and types must be well formed. Extend contexts with fresh variables.

```text
x:A ∈ Γ                             ⇒ Δ;Γ ⊢ x : A
c:A ∈ signature                     ⇒ Δ;Γ ⊢ c : A
Δ;Γ,x:A ⊢ e : B                     ⇒ Δ;Γ ⊢ λx:A.e : A → B
Δ;Γ ⊢ e : A → B,  Δ;Γ ⊢ u : A      ⇒ Δ;Γ ⊢ e u : B
Δ,α;Γ ⊢ e : A,  α ∉ FV(Γ)           ⇒ Δ;Γ ⊢ Λα.e : ∀α.A
Δ;Γ ⊢ e : ∀α.A,  Δ ⊢ B : ⋆          ⇒ Δ;Γ ⊢ e @B : A[B/α]
```

Public terms cannot mention runtime region names, addresses or heaps. We exclude reference comparison, type inspection operations, `seq`, `fixST` and `IO`.
`fix` is the ordinary fixed-point operator, distinct from `fixST`, which lets a computation refer to its own result.

## 2. Evaluation

### 2.1 Runtime names and judgments

Only at runtime, add rigid constants `ρ` to types and `ℓρ` and `run[ρ,H](m)` to terms.
`ρ` is a region name, `ℓ` an address within that region and `H` a finite map from addresses to **possibly unevaluated terms**.
Region names come from a countably infinite set and addresses from the positive integers. Pass the finite set `N` of generated region names into inner evaluations as well.
Choose fresh region names outside `N` and never remove them from `N`, even after exit. Addresses need only be fresh within their own region.

```text
N ; e → N′ ; e′                 ordinary evaluation
N ; H ; m ↝ρ N′ ; H′ ; m′       execution of a computation in region ρ
```

We omit `N` below. Only `RunStart`, the entry rule for `runST`, adds a name to `N`. Rules with a transition premise carry its change into the conclusion.
`→*` and `↝ρ*` denote the respective finite iterations, including zero steps.

Ordinary values are `λx:A.e`, `Λα.v` (where `v` is a value), `ℓρ`, proper prefixes of valid constant application sequences (including bare constants),
and full applications of `pure`, `bind`, `newSTRef`, `readSTRef` and `writeSTRef`.
An application sequence takes all type arguments corresponding to the signature's leading universal quantifiers, then 1, 2, 1, 1 and 2 term arguments respectively.
For `fix` and `runST`, a root rule applies once each has received one type argument and one term argument.
The final form of execution is `pure @ρ @A u`, where `u` need not be a value.

### 2.2 Ordinary evaluation rules

```text
(λx:A.e) u            → e[u/x]
(Λα.v) @B             → v[B/α]
fix @A f              → f (fix @A f)
runST @A p            → run[ρ,∅](p @ρ)           ρ ∉ N,  N′ = N ∪ {ρ}
run[ρ,H](pure @ρ @A u) → u

e → e′                ⇒ e u → e′ u
e → e′                ⇒ e @B → e′ @B
e → e′                ⇒ Λα.e → Λα.e′             premise in type context Δ,α
H ; m ↝ρ H′ ; m′      ⇒ run[ρ,H](m) → run[ρ,H′](m′)
```

Call the exit rule for `run` `RunReturn` and the rule performing one execution step within `run` `RunStep`.
`runST` creates a region and then executes `p @ρ` without evaluating `p` first.
On exit the heap disappears, but `ρ` and `ℓρ` inside the result remain.

### 2.3 Execution rules

The state argument of the following `ST` operations is `ρ`. Other type arguments follow the signature. For example, `bind (pure u) k` abbreviates
`bind @ρ @A @B (pure @ρ @A u) k`. The rules do not inspect typing evidence.

```text
m → m′                 ⇒ H ; m ↝ρ H ; m′
H ; m ↝ρ H′ ; m′       ⇒ H ; bind m k ↝ρ H′ ; bind m′ k
r → r′                 ⇒ H ; readSTRef r ↝ρ H ; readSTRef r′
r → r′                 ⇒ H ; writeSTRef r u ↝ρ H ; writeSTRef r′ u

H ; bind (pure u) k    ↝ρ H ; k u
H ; newSTRef u         ↝ρ H[ℓ ↦ u] ; pure ℓρ       ℓ ∉ dom(H)
H ; readSTRef ℓρ       ↝ρ H ; pure u              H(ℓ) = u
H ; writeSTRef ℓρ u    ↝ρ H[ℓ ↦ u] ; pure ()      ℓ ∈ dom(H)
```

Both judgments are the least relations generated by the rules above. For example, if `x ∉ FV(m)`, `bind (pure ΩA) (λx:A.m)` can advance to `m`,
but `bind Ω(ST ρ A) (λx:A.m)` cannot finish executing its first argument. State transitions are distinct from evaluation of stored terms.

## 3. Observations and statements

Let `L` be `Ffix` or `FST`. For a closed public term `e : Unit`, write `e ⇓N` if
there exist `N′` and an ordinary value `v` such that `N ; e →* N′ ; v`. Write `⇓` for the case `N = ∅`.
There is no initial heap. `N` merely reserves unavailable names. We observe convergence, comparing neither step counts nor addresses.
Applying `@Unit () ΩUnit` distinguishes the two projections of Boolean type `∀α.α → α → α`.

Let `C` be a public term of `L` satisfying `∅;z:A ⊢ C : Unit`. The variable `z` may occur arbitrarily often, including under binders.
Define contextual equivalence of closed `e,f : A` by

```text
e ≈L f : A   ⇔   for every C, (C[e/z] ⇓ ⇔ C[f/z] ⇓)
```

**Theorem 1 (Type safety and isolation).** Every finite execution from a closed public term `e : A` preserves the result type and well-formedness of live heaps.
The reached configuration is an ordinary value or can step. An executing `ST ρ B` is final for execution or can step with its heap.
Every read and write targets an allocated cell in the region of that execution. No access reaches a discarded region.

**Theorem 2 (Noninterference and equations for local computations).** In a well-formed configuration, consider a segment suspending outer execution for ordinary evaluation of a quiescent term.
Each suspended heap stays unchanged throughout the segment. Fix the starting term, set of generated names and store types. Replacing each suspended heap
with any well-formed contents of the same store type leaves the set of finite ordinary evaluation prefixes unchanged.
For any closed public term `e : Unit` and finite sets `N,M`, `e ⇓N ⇔ e ⇓M`.
Furthermore, the following hold for arbitrary closed public terms `u,v : A`. Take `s,r,w` fresh.

```text
runST @A (Λs. pure @s @A u) ≈FST u

runST @A (Λs. bind (newSTRef u) (λr:STRef s A.
                   bind (writeSTRef r v) (λw:Unit. readSTRef r))) ≈FST v
```

**Theorem 3 (Preservation of contextual equivalence).** For every closed `Ffix` type `A` and closed terms `e,f : A`,

```text
e ≈Ffix f : A   ⇒   e ≈FST f : A
```

The right side allows all public contexts using `ST`. The embedding of terms on both sides is the identity.
This claim does not require every term using `ST` to have a behaviorally equivalent `Ffix` term.
Sections 6–8 prove this implication by back-translating contexts into `Ffix`. The converse follows because old contexts are already extended contexts
and no new rule applies to a closed term built solely from old syntax.

**Corollary 4 (Reduction at old types).** For every closed `Ffix` type `A` and closed `FST` term `p : A`,
there exists a closed `Ffix` term `q : A` such that `p ≈FST q : A`.
Only the exposed type `A` must be old. This restriction does not apply to content types of cells inside `p`.

## 4. Proof of Theorem 1

### 4.1 Store types and execution positions

Allowing active `run` forms anywhere in a term would let β-reduction duplicate them together with their heaps.
When examining derivations, call a term **quiescent** if it contains no active `run`,
and describe execution positions using the following three contexts. A quiescent term may contain `runST` or addresses and need not be a value.

```text
E ::= □ | E u | E @B | Λα.E
K ::= □ | bind K k
P ::= □ | readSTRef □ | writeSTRef □ u
```

Here `u,k` are quiescent. `E` encloses ordinary evaluation, `K` encloses execution of a computation,
and `P` marks a position in a computation demanding ordinary evaluation. Define admissible ordinary positions `U` and execution positions `Xρ` of region `ρ`
by the following mutually inductive grammar. Here `b` is any quiescent term, and the operations of `K,P` belong to `ρ`.

```text
U  ::= b | E[run[ρ,H](Xρ)]
Xρ ::= K[P[U]]
```

Nested active configurations thus form a single chain, ordered from the outside in, as in

```text
E₀[run[ρ₁,H₁](K₁[P₁[E₁[run[ρ₂,H₂]( … )]]])]
```

The innermost term is quiescent. We also show below that transitions preserve this shape.
This decomposition is an invariant to prove for reachable configurations, not a premise of evaluation rules. The segment in Theorem 2 of §3
starts when `U` in the hole of `P` is quiescent and repeats only the ordinary judgment in that hole. Execution of a newly started inner
`run` counts as part of this ordinary judgment. The finite prefixes compared are sequences of the term in the hole paired with `N`.

Typing uses two pieces of auxiliary information:

* `Σ` is the sequence of live regions corresponding to this chain. Each entry is `(ρ,Δρ,Tρ)`, where
  `Δρ` is the type variable context at that `run` and `Tρ` maps addresses finitely to content types well formed in `Δρ`.
* `D` records each retired region, including empty ones. For every address retain the pair of its content type `B` at exit and its local context `Δρ`.
  `D` contains no heap contents and is never consulted by evaluation rules.

`N` is the disjoint union of live names, retired names and initially reserved names.
Types at each position may use outer live names and retired names. Inside a `run` they may also use its own region.
No `Tρ` contains names of live regions further inside. Below, “outer” means the prefix in scope at that position.

Typing quiescent terms extends §1 with the following address rules:

```text
ρ belongs to the in-scope part of Σ, Tρ(ℓ) = B
  ⇒ ℓρ : STRef ρ B                           (weakened to the current Δ)

D(ρ,ℓ) = (Δρ,B),  θ : Δρ → Δ
  ⇒ ℓρ : STRef ρ (Bθ)                        (well-formed simultaneous type substitution)
```

Choose `θ` in the second rule separately per occurrence, requiring `Bθ` itself to be well formed there. For example, a result hiding a cell of type `α → α` created under `Λα`
may be duplicated after exit and instantiated at two distinct types. This rule is unavailable for live cells.

Define configuration well-formedness as follows.

1. Follow typing from §1 from the outside to each context hole. Extend `Δ` only at `Λα` in `E`.
   The term variable context at an execution position is always empty. Type `K,P` by typing applications of the respective constants.
2. At `run[ρ,H](m) : A`, require `A` well formed outside and `ρ` absent from the names in scope outside.
   This tests membership in a prefix of the live sequence and in `dom(D)`. Content types of retired records may mention `ρ`.
   Inside, extend `Σ` by `(ρ,Δ,Tρ)` and require `m : ST ρ A`.
   Require `dom(H) = dom(Tρ)` and each `H(ℓ)` to be a quiescent term of type `Tρ(ℓ)` in the environment immediately after this extension.
   Checking all cells simultaneously against one `Tρ` permits cyclic references between cells.
3. All `run` forms in the chain have distinct names. All heap contents, side terms and the innermost term are quiescent.
   For each record `(Δρ,B)` of `D`, require `FV(B) ⊆ Δρ` and every region name in `B` to be live or retired.
   Treat the type variables in records as bound.

### 4.2 Structural lemmas

**Weakening and substitution.** Typing of existing quiescent terms is preserved by adding a fresh address to a live store type, a fresh region to the outer in-scope sequence,
a fresh retired region to `D`, or new variables to the type and term contexts.
With the same in-scope region sequence and `D`, the following two statements hold.

```text
Δ;Γ,y:B ⊢ e : A,  Δ;Γ ⊢ u : B   ⇒ Δ;Γ ⊢ e[u/y] : A
Δ;Γ ⊢ e : A,  θ : Δ → Δ′         ⇒ Δ′;Γθ ⊢ eθ : Aθ
```

In the second formula each live region's `Δρ` is a common prefix of both contexts, and `θ` is the identity there.
In particular, `α` in the innermost `(Λα.v) @B` is not free in any live store type outside it.

Induct on typing derivations of quiescent terms. For variables use typing of the substituted terms. Constants have closed signatures.
For either abstraction choose a fresh bound variable and extend the substitution. For applications reconstruct the premises. At type application use
`(A[B/α])θ = (Aθ)[Bθ/α]` after renaming bound variables. The hypotheses fix content types of live addresses.
For retired addresses compose the substitution from the record with the current substitution. Weakening leaves existing lookups unchanged. □

**Region exit.** Removing the innermost `ρ` from `Σ` and moving each `Tρ(ℓ)` to `D` preserves typing of inner quiescent terms.
Indeed, `ρ` in types remains well formed as a retired name. For `ℓρ` choose the identity substitution (weakened if necessary) in the second rule.
Even if a previously retired inner record mentions `ρ`, the name is unchanged. Weakening `D` preserves prior outer derivations. □

**Context reconstruction.** Preserving the hole's type preserves the type of the entire context. In `E` the hole type is a function type at term application, a universal type at type application,
and the body's type in the extended context at type abstraction. One layer of `K` builds `ST ρ A` from `ST ρ B` and `B → ST ρ A`.
Reads and writes in `P` require `STRef ρ B`; the second write argument retains type `B`.
At each `run` boundary return from `ST ρ A` to the outer `A`. Apply these steps from the inside out.
Inner allocation changes neither outer heaps nor side terms, so existing typing requires only weakening. □

### 4.3 One-step preservation

The initial term is quiescent and well formed with empty `Σ,D`. Consider a step derivation from a well-formed configuration.
Tracing context rules upward crosses only the `E,K,P` contexts of §4.1 and `run` boundaries.
A `U` containing `run` is not an ordinary value: with empty `E` its head is `run`; for abstraction use induction on the body;
for application the left side is not a value, ruling out a constant application sequence. An `Xρ` containing `run` is not `pure u`.
If both `K,P` are empty use the preceding fact. Otherwise the outermost operation is `bind` or a read or write.
With an inner `run` and nonempty `K`, the whole term is an ordinary value, and an execution step must descend into the first argument. If `K` is empty and `P` a read or write,
the reference argument containing the inner `run` is not an address, so the step must descend there. For the remaining outer frames of `E`, while the inner term is not a value,
only congruence applies. Thus no root rule can jump over an unfinished `run` to substitute, store or discard a region.
In particular, substituted arguments, λ-bodies and `bind` continuations are quiescent.
Consider each root rule:

* Term β-reduction and type β-reduction preserve typing by substitution (§4.2). Since `f : A → A`, unfolding `fix @A f` still gives type `A`.
  Terms substituted or duplicated are quiescent.
* In `RunStart`, `p : ∀s.ST s A`. Adding fresh `ρ` and empty `Tρ,H` gives `p @ρ : ST ρ A`.
  Since `A` is well formed outside, it excludes `ρ`. The new `run` adds exactly one layer at the existing execution position.
* In `RunReturn`, typing of `pure` gives `u : A`. The region exit lemma yields
  `u : A` outside even after discarding the heap. We do not assume that references disappear from `u` itself.
* For `bind (pure u) k`, some `B` gives `u : B` and `k : B → ST ρ A`, so `k u : ST ρ A`.
* For `newSTRef @ρ @B u`, we have `u : B`. At an unused `ℓ`, extend `Tρ` with `ℓ ↦ B`
  and `H` with `ℓ ↦ u` simultaneously. Since `K` up to the root of the execution judgment binds no type variables,
  this `B` is well formed in precisely `Δρ`. Weaken existing cells. The returned `ℓρ` has type `STRef ρ B`.
* For reads and writes, `ℓρ : STRef ρ B`. Since `ρ` is active, the retired rule cannot apply, so `Tρ(ℓ) = B`.
  For a read, `H(ℓ) : B` gives `pure (H(ℓ)) : ST ρ B`. For a write, replace one entry with the new `u : B`,
  leaving `Tρ` unchanged and obtaining `pure () : ST ρ Unit`.

By context reconstruction the entire step preserves typing and well-formedness. In particular, even when `RunStep` updates the inner heap,
it performs no operation on the outer `H`. □

### 4.4 Progress and isolation

Under any well-formed outer environment and type variable context of §4.1, with empty term variable context, prove the following simultaneously:

```text
U : A          ⇒ an ordinary value or an ordinary step
Xρ : ST ρ A    ⇒ pure @ρ @A u or an execution step with the corresponding H
```

In the second statement `ρ` names the `run` enclosing the execution position. Induct in lexicographic order on the size of the term's syntax tree
and the judgment rank (ordinary evaluation 0, execution 1). We do not induct on heap contents.

Ordinary evaluation has no variable case. λ-abstractions, addresses and bare constants are values. A type abstraction steps inside if its body steps and is a value if its body is a value.
For `run`, execution of the proper subterm steps or reaches `pure` and can return. For term and type applications use congruence if the left side steps.
If the left side is a value, typing inversion leaves only the corresponding abstraction or a constant prefix accepting the next argument.
For an abstraction apply β. Extending a prefix by one yields a value or enables a root rule for `fix` or `runST`.
Even in a nonempty type variable context no rule identifies a type variable with a function or universal type.

If the execution position is quiescent or both `K,P` are empty, the term is also a `U`. Lower the rank and use the first statement,
lifting any ordinary step. If it is a value, type `ST ρ A` and the signature leave only the five full applications.
In the remaining case, with an inner `run` and at least one of `K,P` nonempty,
the grammar directly gives a full application of `bind`, `readSTRef` or `writeSTRef` at the outside. Here we do not apply the first statement to the same term.

`pure` finishes. The first argument of `bind` is an `Xρ`, with empty `K,P` if quiescent, and otherwise with the outermost `bind` removed from `K`.
As it is a proper subterm, apply the second statement and either lift a step or remove `pure`.
For allocation some address lies outside the finite `H`. The reference argument of a read or write is quiescent or a `U` in the hole of `P`. As a proper subterm it admits
the first statement. Lift a step if present. Only an address `ℓσ` can be a value of type `STRef ρ B`. Injectivity of the type constructor gives `σ = ρ`.
Uniqueness of region names rules out `ρ` being retired or an outer region. The live address rule and domain agreement give
`ℓ ∈ dom(H)`. Hence the read or write root rule applies.

No value form admits an ordinary step, and `pure` admits no execution step. Thus root and congruence rules never compete in these cases.
Since congruence premises also decrease the same measure, the same induction yields step uniqueness once name and address choices are fixed.
Iterate §4.3 by induction on the step count from the initial configuration and apply progress at every reached configuration to obtain Theorem 1. □

## 5. Proof of Theorem 2

### 5.1 Outer heaps and names

Consider the interval from the start of ordinary evaluation of a quiescent term until control returns to a rule outside that evaluation.
The ordinary judgment takes no outer `H` argument. The sole rule opening a `run` starts with an empty heap,
and `RunStep` passes only that `run`'s heap. All three execution rules using an ordinary step
return the caller's `H` unchanged. Thus, given the same term and reserved names, even after replacing outer heap contents with other well-formed contents,
we can replay any finite ordinary evaluation derivation step for step. Each outer heap retains its respective initial contents.
The claim does not cover a later read by the outer computation after control returns.

For different reserved names, maintain a partial bijection between the names actually generated in the two executions. Start with an empty correspondence for public terms.
When one side generates a name, choose a name neither reserved nor generated on the other side and extend the correspondence.
Do the same for addresses within each region. All other rules commute with consistent renaming.
In particular, substitution commutes with renaming, and heap lookup and overwrite at corresponding addresses operate on renamed copies of the same term.
Retain correspondences for retired regions too. Induction on finite derivations therefore transfers arrival at a value both ways, giving `⇓N ⇔ ⇓M`. □

### 5.2 Eliminating local computations in contexts

For each equation in §3 write `R` for its left side and `q` for the corresponding right side. From the moment ordinary evaluation demands `R`,
each has a finite sequence returning to `q` without evaluating `q` itself. The first equation takes 3 steps: entry, type β and exit.
For the second equation, after entry and type β, let `k ≔ λr:STRef ρ A. bind (writeSTRef r v) (λw:Unit. readSTRef r)`. Execution proceeds as follows:

```text
∅       ; bind (newSTRef u) k
↝ρ {ℓ↦u} ; bind (pure ℓρ) k
↝ρ {ℓ↦u} ; k ℓρ
↝ρ {ℓ↦u} ; bind (writeSTRef ℓρ v) (λw:Unit. readSTRef ℓρ)
↝ρ {ℓ↦v} ; bind (pure ()) (λw:Unit. readSTRef ℓρ)
↝ρ {ℓ↦v} ; (λw:Unit. readSTRef ℓρ) ()
↝ρ {ℓ↦v} ; readSTRef ℓρ
↝ρ {ℓ↦v} ; pure v
```

Exit leaves `v`. In neither sequence does the fresh name appear in the result. The cases of §4.4 also establish uniqueness, up to name and address choices,
of the next evaluation position and root rule. Thus neither sequence can switch to another computation partway through.

Replace `z` in arbitrary `C` with a fresh marker `•` of type `A`. The marker is not a value and has just one ordinary root rule,
`• → q`. The proof of §4 applies to this auxiliary system too. The marker is quiescent and unaffected by substitution.
Since `q` is a public term of the same closed type, the step preserves typing and admissible shape. The classification of values is unchanged.
Thus once names and addresses are fixed, execution of `C[•/z]` ends in a value or continues forever.

Simultaneously replace markers throughout the term and all heaps by `R` or by `q`. Since both are closed, replacement commutes with term
and type substitution. By induction on value syntax, values containing markers remain values under either replacement. Indeed, the marker itself is
not a value, λ-bodies and term arguments to constants need not be values, and type abstractions admit induction on their bodies.
Thus each non-marker root rule maps to one step under either replacement, including the value condition on type β and heap lookups and updates.
The marker root rule maps to the nonempty finite sequence above on the `R` side and to 0 steps on the `q` side. Lift each sequence to the original position
by congruence (§2). Extra names on the `R` side remain neither in the result nor in the outer heaps, so keep them reserved
and extend the correspondence of §5.1.

Thus finite converging sequences converge under both replacements. No infinite sequence can have a tail consisting solely of marker root steps:
each such step decreases the total number of markers in the configuration, including all heaps, by one. Hence infinite sequences remain infinite under both replacements.
By uniqueness (§4.4) and renaming (§5.1), a closed public term with an infinite sequence has no finite sequence to a value.

Thus `C[R/z] ⇓ ⇔ C[•/z] ⇓ ⇔ C[q/z] ⇓`. Theorem 2 follows even when the context discards or duplicates the computation or stores it unevaluated in a heap. □

## 6. Proof strategy for Theorem 3 and back-translation

We give a typed translation `ᵇ` that is the identity on old types and terms and show `p ⇓ ⇔ pᵇ ⇓` for closed public `p : Unit`.
The difficulty is that `b` in `newSTRef @s @b` may itself be a type variable. Even if only finitely many types arise in execution,
under `Λb` we cannot use an equality between `b` and a particular type.

Instead we obtain the term needed for a read by **replaying execution from just after allocation of that cell up to the write**.
Creating the read and write functions within the same allocation lets them share the same `b`.
However, when the reference used to write was itself read from another cell, merely returning to just after allocation
does not ensure that this reference carries the current search mark. Section 7 enumerates finitely many paths the reference can take;
§8 shows that at least one must succeed.

### 6.1 Type erasure and evaluation

Erase type annotations on terms, `Λ` and `@`. Keep the number of term arguments required to execute constants and retain address owners
and region names of `run`. After erasure use the call-by-name evaluation of §2 with type rules and type arguments removed.
For example, `runST p` steps to `run[ρ,∅](p)`. Write `|e|` for the erased term. Erase each content term in a heap.
Erased values are λ-abstractions, addresses, constants with fewer than the required term arguments, or full applications of the five operations in §2.1.
Erasing type arguments leaves no region index on `pure` and similar operations. Read and write addresses must match the active region.

Each typed step maps to 0 erased steps for type β and 1 step for every other root rule.
This follows from `|e[B/α]| = |e|`, `|e[u/x]| = |e|[|u|/x]` and induction on congruence rules.
Values map to values. A sequence of type β-steps alone is finite because each decreases the total number of type abstraction and application nodes in the term, including all heaps.
With names and addresses fixed there is also at most one erased step. In ordinary evaluation, stepping in function position excludes root rules for λ, `fix`
and `runST`, and the final form inside `run` admits no execution step. In execution the five operations admit no ordinary step.
When the first argument to `bind` is `pure` or a read or write targets an address, those arguments do not step.
For the remaining congruence rules induct on the same measure as in §4.4.
Thus for closed public terms, the sequence to a value or infinite sequence given by Theorem 1 remains respectively a sequence to a value or an infinite sequence after erasure,
ruling out the other outcome. This also applies to the old language. When examining erased execution we choose a sequence obtained in this way.
In particular, ownership of each read and write target and the distinction between live and retired regions carry over from Theorem 1.
Here we allow only observations arising from typed public contexts after erasure.

### 6.2 Representing references by two operations

The following are abbreviations for `Ffix` types. Set `X × Y ≔ ∀r.(X → Y → r) → r` and
`⟨x,y⟩ ≔ Λr.λf:X → Y → r.f x y`. The type `d` is the result type of applying a continuation.

```text
Ref(d,b)   ≔ ((b → d) → d) × (b → d → d)
Alloc(d)   ≔ ∀b. b → (Ref(d,b) → d) → d
Act(d,b)   ≔ Alloc(d) → (b → d) → d
Handler    ≔ ∀a. (∀d. Act(d,a)) → a
```

The first component of `Ref` passes the term read to a continuation. The second executes the remaining computation after writing.
Let `ᵇ` translate `ST S B` to `Act(Sᵇ,Bᵇ)` and `STRef S B` to `Ref(Sᵇ,Bᵇ)`.
Translate other types and old syntax recursively, preserving their structure. `h : Handler` is a closed old term defined in §7. Replace constants as follows:
`π₁,π₂` are product projections.

```text
pureᵇ       ≔ Λs a.λx.   λl k. k x
bindᵇ       ≔ Λs a b.λm f. λl k. m l (λx. f x l k)
newSTRefᵇ   ≔ Λs a.λx.   λl k. l @a x k
readSTRefᵇ  ≔ Λs a.λr.   λl k. (π₁ r) k
writeSTRefᵇ ≔ Λs a.λr x. λl k. (π₂ r) x (k ())
runSTᵇ      ≔ h
```

Annotate each λ with the corresponding argument type of the translated signature. Given `l : Alloc(s)`, check that each body has type `s`.
For `pure`, `k : a → s` and `x : a`. For `bind`, `k : b → s` and `f x : Act(s,b)`, so
`λx.f x l k : a → s` can be passed to `m l`. For allocation, `l @a x : (Ref(s,a) → s) → s`.
For reads and writes, pass `k : a → s` to the first projection of `r : Ref(s,a)` and `x : a` and `k () : s` to its second projection.
The translated signature of `runST` is `Handler`. Section 7.4 establishes the type of `h`.

**Translation lemma.** If `Δ;Γ ⊢ e : A`, then `Δ;Γᵇ ⊢ eᵇ : Aᵇ` in the old language. Moreover,
`(e[u/x])ᵇ = eᵇ[uᵇ/x]`, and translation is the identity on types and terms built entirely from old syntax.
Indeed, `(A[B/α])ᵇ = Aᵇ[Bᵇ/α]` follows by structural induction on types. Even for `ST,STRef`, choosing fresh binders in the abbreviations
lets us substitute the induction hypotheses for both arguments. Similarly `FV(Aᵇ) = FV(A)`. In the induction on typing,
use the definition of `Γᵇ` for variables, the computations above for constants, free variable equality for type abstraction and type substitution equality for type application.
For term abstraction and application apply the same rule to the translated premises. Commutation with term substitution follows by structural induction since translations of constants are closed,
variables remain unchanged and binders can be renamed in both abstractions. Identity follows by definition of each old syntax clause. □

## 7. The execution function `h` in `Ffix`

### 7.1 History and search specification

The following definitions abbreviate `Ffix` terms. An n-ary product takes one eliminator. For fields
`Xᵢ₁,…,Xᵢₖ` of alternative `i` of a sum, write `Cᵢ(r) = Xᵢ₁ → … → Xᵢₖ → r`. With no arguments, `Cᵢ(r) = r`.

```text
X₁ × … × Xₖ   ≔ ∀r.(X₁ → … → Xₖ → r) → r        (x₁,…,xₖ) ≔ Λr.λc.c x₁ … xₖ
Finite sum     ≔ ∀r.C₁(r) → … → Cₘ(r) → r        injᵢ(x₁,…,xₖ) ≔ Λr.λc₁ … cₘ.cᵢ x₁ … xₖ
Option X       ≔ None | Some(X)
N₀             ≔ ∀r.(r → r) → r → r              0 ≔ Λr.λc z.z    succ n ≔ Λr.λc z.c (n @r c z)
List X         ≔ ∀r.(X → r → r) → r → r          [] ≔ Λr.λc z.z   x::xs ≔ Λr.λc z.c x (xs @r c z)
```

Each λ takes its annotation from the type on the left. Eliminate by type application to the result type and term application to branch functions. For instance, projection `i` of a product is
`p @Xᵢ (λx₁ … xₖ.xᵢ)`. Booleans are a two-way sum with no arguments. A conditional evaluates only the selected branch.
An explicit `let x = v in e` means `(λx:X.e) v` for `v : X`. For a function named by `≔`,
abstract the arguments on the left in order and substitute the expression directly at use sites. For a product or sum pattern argument,
receive a single variable and eliminate it in the body. Use fresh bound variables when expanding all abbreviations.

Within a `runST`, number only allocations, writes and reads consecutively from 1. Count inner `runST` computations separately.
Use the allocation number itself as the address. The history `L : Log` lists the following symbols and contains no content terms:

```text
A(i)   allocate address i at time i
W(i)   write to address i
R(i)   read from address i
```

For `L[r] = R(i)`, let `src(L,r)` be the position of the last `A(i)` or `W(i)` before `r`.
A history is well formed if each `A(i)` occurs at position `i` and every `W(i)` or `R(i)` is preceded by `A(i)`.
Then `src` always exists. Write `L≤j` for the first `j` entries (the whole history if `j` exceeds its length).

When `L[t]` reads or writes address `i`, the search replays execution from just after allocation of `i` until just before that operation.
A **candidate path** `P : Plan` is a sequence of pairs satisfying the following conditions. The empty sequence is allowed.

```text
i < w₁ < r₁ < … < wₘ < rₘ < t
L[rⱼ] is a read,  src(L,rⱼ) = wⱼ
```

A pair `(w,r)` directs the term stored at `w` straight to the read at `r`.
Set `Plan = List (N₀ × N₀)`. To obtain the candidate list `plans(L,i,t)`, generate all subsequences of `i+1,…,t−1`,
group adjacent elements of each even-length subsequence into pairs from the front and filter by the conditions. A right fold combines cases including and excluding each number.
To compute `src`, scan a history prefix from the left, updating the matching position. All these operations need only natural number iteration and list folds.
Set `src` to 0 for a non-read position or failed lookup. Subsequence generation returns `[[]]` on the empty sequence. For each subsequence of the tail,
produce first the version without the head and then the one with it. Every subsequence belongs to one of these cases according to whether it includes the head,
so induction on length proves exhaustive enumeration. Pairing adjacent entries and unpairing are mutual inverses on even-length sequences.
Thus filtering retains all candidates satisfying the conditions above. In particular the empty candidate always remains.

**Computing with finite data.** The proof below requires that folding over candidates not evaluate later searches or cell contents prematurely.
Write `↠` for finite head reduction in erased `Ffix` and define representations of finite data as follows.
`p ⊩ d` means that the closed term `p` represents the metalanguage datum `d`. Require each of the following conditions for arbitrary closed terms
`c,z,c₁,…`. Stop **as soon as the term on the right is reached**, without requiring a value.

```text
Product            p c ↠ c x₁ … xₖ                  each xⱼ ⊩ dⱼ
Sum, alternative i p c₁ … cₖ ↠ cᵢ x₁ … xₗ          each xⱼ ⊩ dⱼ
Natural number     p c z ∈ I(n,c,z)
List               p c z ∈ B(ds,c,z)

I(0,c,z)       = {p | p ↠ z}
I(n+1,c,z)     = {p | p ↠ c q, q ∈ I(n,c,z)}
B([],c,z)      = {p | p ↠ z}
B(d::ds,c,z)   = {p | p ↠ c x q, x ⊩ d, q ∈ B(ds,c,z)}
```

Existentially quantify `xⱼ,x,q` on the right. Each relation is closed backward under finite head reduction.
For example, `p ↠ q` implies `p c z ↠ q c z`. By β-reduction of Church constructors, products, sums,
zero, successor, nil and cons built from representations satisfy the conditions above. Suppose the fold base `z` represents the answer for the empty list and `c x q`
represents one step's answer given representations of an element and the remaining answer. Then by the definition of `B` and backward closure, induction on length shows
that the fold represents the answer for the entire list. For `I` use the same two steps of reasoning for zero and successor.

Here are the concrete iterations and folds. Each scan uses one of the finite data types above for its state, instantiating `r` with that type.
Each invariant follows from the base and single-element update, so the preceding argument gives a representation of the result.

* Iterating `(u,v) ↦ (v,v+1)` from `(0,0)` with natural number `n` gives `(max(n−1,0),n)`.
  Define `pred n` as its first projection. Iterating `pred` on `x` a total of `y` times gives `max(x−y,0)`.
  For the zero test start at true and update with constant false.
  This gives `x ≤ y` and, by comparing in both directions, equality.
* For concatenation, right-fold cons over the left list with the right list as base. For reversal start from the empty list and append each element from right to left.
  A right fold after reversal scans the original from the left. To decompose into head and tail, take the second projection of the right fold from `([],None)`
  with `x,(ys,_) ↦ (x::ys, Some (x,ys))`. The first projection equals the suffix processed so far.
* Carry a counter starting at 0 and increment it by one during a left scan. Each update gives a position number; the final count is the length.
  Appending only elements satisfying a predicate gives an order-preserving filter. Filtering positions `≤ j` gives `L≤j`.
  For `src(L,r)`, first obtain the address read at position `r` as an `Option N₀`. Each time a store to that address occurs at a position below `r`,
  overwrite the answer with that position. Starting at 0, this maintains the last matching position in the processed prefix.
* Generate `1,…,t` by `t` iterations and filter by `i < j < t`. Each stage of subsequence generation is a right fold replacing each `ys` by
  `[ys,x::ys]` and concatenating the results. To form adjacent pairs, scan from the left starting at `([],None)`.
  If no number is pending, hold the current number. Otherwise append the pair in order and clear the pending number.
  The length is odd precisely when a number remains at the end. Right-fold conjunction over the pair conditions with true as base.

Thus `plans`, history and number updates, and branching all preserve representations. In particular, the condition on `q` in `B` does not require evaluating `q` on the spot.
That is why §7.3 can specify a divergent term as the base.

### 7.2 Types of states and references

Fix the result type `a` of `h`.
The following `S,D` abbreviate types only here and in §8. They are unrelated to the retired region records of §4.

```text
Mode    ≔ Main | Seek(Log, N₀, N₀, Plan, a)
S       ≔ Log × N₀ × Mode
D       ≔ S → a
G b     ≔ (b → N₀ → a) × ((b → D) → N₀ → a)
Mark b  ≔ Option (N₀ × G b)
Start b ≔ Mark b → D

h ≔ Λa. λp:∀d.Act(d,a).
      p @D alloc ret ([],0,Main)

ret : a → D
ret x (L,n,Main)             ≔ x
ret x (L,n,Seek(J,t,u,P,F))  ≔ F
```

The components of `S` are the history `L` so far, the upper bound `n` on used search IDs and the execution mode.
`Seek(J,t,u,P,F)` searches for time `t` in a known history `J`. Here `u` is the current search ID, `P` the remaining path,
and `F : a` the term to continue with on failure. The first component of `G b` receives the written term, the second the read continuation.
Both additionally receive the upper bound on IDs as increased during search. `S` is independent of `b`.

Build the triple of `S` and the `Mode,Mark` values directly with the constructors above. Decompose them by Church elimination,
passing the fields to the corresponding continuation. For instance, to decompose `Some (u,g)` at result type `a`, pass `λp.p @a (λu g.… )` to the right branch.
Receive `F,g` as the very terms put into the constructors, without inspecting them as data. To change the state,
rebuild the constructor from the decomposed components. Only decomposition of `P` in §7.4 uses the list head and tail of §7.1.
In this expansion, numbers and lists need agree only in the sense of `⊩`, whereas the terms `F,g` passed along agree up to α-equivalence.
For example, where the state has already been decomposed, `(s + E)[n′]` abbreviates the syntax `(L ++ [E], n′, M)`.
Thus no prior reduction of a state in argument position is needed.

Use `k : Ref(D,b) → D` received at allocation of `i` to make the following local definitions.
Here `x : b` is the initial content. Section 7.4 defines `read` and `write`.

```text
alloc : Alloc(D)
alloc @b x k (L,n,M) ≔
  let i = length L + 1
      B = L ++ [A(i)]
      start = fix @(Start b) (λself:Start b. λm:Mark b.
                k ⟨read @b i x self m, write @b i x self m⟩)
  in store @b i B start x (start None) (L,n,M)
```

`B` is the history through allocation. `start` calls the same `k` with a changed mark `m`.
One unfolding of `fix` exposes the λ accepting `m`. Building the pair alone does not evaluate `self`.
The reference functions close over `k`, `x` and `start`. We use neither a uniform heap content type nor a test for type equality.
Write `T(i,x,k)` for the expression defining `start` and `R(i,x,k,m)` for its pair. The latter's `self` is exactly the former expression.
After type erasure, unfolding `fix` and taking two term β-steps gives the following nonempty finite sequence:

```text
T(i,x,k) m s ↠ k R(i,x,k,m) s
```

### 7.3 Search

`find` invokes the supplied `start`, passing control to the appropriate component of `g : G b` only upon reaching the target.
`J` extends at least through the target. The `F` in the first argument to `foldr` is the unevaluated remainder of the search.
Here `foldr c z ps` abbreviates `ps @a c z`.

```text
find : ∀b. N₀ → Start b → Log → N₀ → G b → N₀ → a
find @b i start J t g n ≔
  let u = n + 1 in
  foldr (λP F. start (Some (u,g)) (J≤i, u, Seek(J,t,u,P,F)))
        Ωa (plans(J,i,t))
```

Each candidate starts just after the same allocation. A failed candidate returns `F` itself, passing no term from the trial to the next candidate.
Thus another candidate may reuse the same ID `u`. Section 8 shows that neither `Ωa` for exhausted candidates nor the unused components denoted below by
`–` (the `Ω` of the respective type) are demanded.

### 7.4 Defining individual operations

```text
read  : ∀b. N₀ → b → Start b → Mark b → (b → D) → D
write : ∀b. N₀ → b → Start b → Mark b → b → D → D
```

Omit `@b` on `read,write` below. In each operation write `s = (L,n,M)` and `j = length L + 1`. Let `s + E` append one event `E` to the history,
and `s[n′]` change only the upper bound to `n′`. Both `read` and `write` first perform the following case analysis.

* If `M = Seek(J,t,u,P,F)` and `j = t`, check whether `P = []` and `m = Some (u′,g)` with `u′ = u`. Only in that case does
  `write i x start m v q s` proceed to `(π₁ g) v n` or `read i x start m f s` to `(π₂ g) f n`.
  Otherwise proceed to `F`. Here we pass the target arguments without performing the operation.
* In all other cases use the definitions below. `q : D` is the rest of the computation after writing, and `f : b → D` is the read continuation.

```text
write i x start m v q s ≔ store @b i (L ++ [W(i)]) start v q s

read i x start m f s ≔
  let w = src(L ++ [R(i)],j)
  in if w = i then f x (s + R(i))
     else find @b i start L w ⟨λv n′. f v ((s + R(i))[n′]), –⟩ n
```

Thus if there has been no write, pass the initial content. Otherwise obtain the term from that write and return
to the `f` and history **of the caller that requested the read**. The search does not evaluate the content, even when the reader discards it.

Allocation and writing share `store`. Here `B` is the history through this operation, `v` the term to store and `q` the ordinary continuation.

```text
store : ∀b. N₀ → Log → Start b → b → D → D
store @b i B start v q (L,n,M) ≔
  case M of
    Seek(J,t,u,(w,r)::P,F) when length B = w →
      find @b i start J r
        ⟨–, λf n′. f v (J≤r, n′, Seek(J,t,u,P,F))⟩ n
    otherwise → q (B,n,M)
```

When the path so directs, hold `v : b` on the `w` side and search for the read at `r` from the same cell's `start`.
This time pass `v` to the `f : b → D` **obtained by replay** and continue along the original search's remaining path `P`.
This transports marks inside `v` without inspecting its structure.

**Typing `h`.** Under `a` define `ret`, `find`, `store`, `read,write` and `alloc` in that order,
expanding each right-hand side at its use sites. Bind only the recursive `self` with `fix` as in §7.2.

* Both branches of `ret` return `a`. In `find`, `Some (u,g) : Mark b`, so passing this mark and
  the `S` triple to `start` yields `a`. Hence the fold function has type `Plan → a → a` and its base also has type `a`.
* In the designated branch of `store`, `f : b → D, v : b` gives `f v : D`. Applying it to the resumption state returns `a`, so
  `λf n′.…` has the type of the second component of `G b`. The ordinary branch also obtains `a` by passing a state to `q : D`.
* The target branches of `read,write` obtain `a` from the corresponding component of `G b` or from `F`. In an ordinary `read`,
  `f x : D` and the `λv n′.…` passed to the search has type `b → N₀ → a`. In an ordinary `write`,
  pass the state to `store @b i (L ++ [W(i)]) start v q : D`.
* Hence the pair in `alloc` has type `Ref(D,b)`, passing it to `k` yields `D`, and the argument to `fix` has type `Start b → Start b`.
  Since `start None : D`, applying `store` returns `a`, giving `alloc : Alloc(D)`.
  Finally pass `alloc,ret` and the initial state in order to `p @D : Alloc(D) → (a → D) → D` to obtain `a`.
  Abstract over `p` and `a` to obtain the closed term `h : Handler`. □

### 7.5 An example passing through another cell

Let `x` be a cell storing references and `y` a cell allocated later. For example, under `s`,
initialize `x` with `Ω(STRef s Unit)` and use `()` both to initialize and to write to `y`. Consider the last read in this history:

```text
Time        1     2     3         4     5                  6
Operation   A(x)  A(y)  W(x)      R(x)  W(y)               R(y)
                        store y         use result of 4
```

Suppose `3,4` use the result of `1` directly and `6` uses the result of `2` directly. At `6` we search for the term written at `5`.
With the empty candidate, even if we mark at `2`, step `4` independently replays `1` through `3`. During that replay `2` proceeds with
`start None`, so the `y` reaching `5` is unmarked and the candidate fails.
Candidate `[(3,4)]` holds the marked `y` at `3`, searches from `1` for the read continuation of `4` and passes it that `y`.
Now the write function at `5` bears the mark and can return the written term to `6`.

## 8. Correctness of replay

### 8.1 Execution positions under comparison

By §6.1 it suffices to compare head reduction after type erasure on both sides. In §§8.1–8.4, on erased syntax,
let `ᵇ` preserve variables, term abstractions, term applications and `fix` recursively and map the six constants to the erasures of the right-hand sides in §6.2.
For every public term `e`, `|eᵇ| = |e|ᵇ`. Indeed, type abstractions, type applications and λ-annotations disappear on both sides,
so the result follows by definition and structural induction on the remaining syntax. Below, `h,alloc,ret` and similar names also denote erased closed terms.
By §5.1 fix the source addresses to the numbers in §7.1. For one source region,
make explicit as a sequence `K` the continuations pushed when executing the first argument of `bind`. Put the innermost first and set
`[][m] = m` and `(f::K)[m] = K[bind m f]`. Use the following four positions.
Here `i` is an address in this region. Omit the region index on the left of the table.

```text
Position         Source execution term       Translated term
X(m,K)           K[m]                        mᵇ alloc k s
Rd(r,K)          K[readSTRef r]              rᵇ sel₁ k s
Wr(r,v,K)        K[writeSTRef r v]           rᵇ sel₂ vᵇ (k ()ᵇ) s
Give(v,K)        K[pure v]                   k vᵇ s

k = k(K)         k([]) = ret                 k(f::K) = λx. fᵇ x alloc k(K)
sel₁ = λx y.x    sel₂ = λx y.y               s = (L,n,M)
```

Use the representations of §8.2 for runtime addresses on the translated side. Only the source side has a heap.
The `m` of `X` and the `r` of `Rd,Wr` also serve as ordinary evaluation positions. The only ordinary root rules needed there are term β, `fix`
and entry to `runST`. On entry save the outer position and enter `X(p,[])` with an empty heap.
On exit restore the returned term to that position without evaluating it. Use the same rules for outermost ordinary evaluation.

```text
Source move                               Root steps in §2
X(bind m f,K)     → X(m,f::K)                    0
X(readSTRef r,K)  → Rd(r,K)                      0
X(writeSTRef r v,K) → Wr(r,v,K)                  0
X(pure v,K)       → Give(v,K)                    0
X(newSTRef x,K)   → Give(i,K)                    1   A(i), H[i↦x]
Rd(i,K)           → Give(H(i),K)                 1   R(i)
Wr(i,v,K)         → Give((),K)                   1   W(i), H[i↦v]
Give(v,f::K)      → X(f v,K)                     1
Give(v,[])        → return v to the outside      1
```

**Agreement with the original rules.** For entries with 0 steps in the second column the execution terms are definitionally equal. Consecutive 0-step moves only descend into proper subterms of `bind`
or finally move once to `Rd,Wr,Give`. Each 1-step row wraps the corresponding root rule of §2 in `K` and `run`.
Conversely, suppose ordinary evaluation of a computation or reference reaches a value after erasure in a sequence obtained from a typed one. At the same typed position,
only type β can remain as an ordinary step. Any other step would give a step from an erased value, contradicting §6.1.
Type β-steps run out after finitely many steps, at which point the canonical forms argument of §4.4 applies. This leaves only the five operations in the table for computations
and an address in the region for references. If the term is not an ordinary value, descend to the ordinary evaluation position unless an inner `run` is executing.
Thus the table and ordinary evaluation moves exhaust the reachable cases.

**Moves on the translated side.** Erased head reductions remain valid with the remaining arguments appended on the right. Ordinary term β corresponds by commutation with term substitution,
`fix` by direct unfolding, and `runST p` becomes `pᵇ alloc ret ([],0,Main)` by β-reduction of `h`.
Obtain each 0-step row by substituting arguments into the abstractions of §6.2 and expanding projection `πⱼ r` as `r selⱼ`.
Reads and writes therefore demand the reference first. The bottom two rows use β for `k(f::K)` and the `Main` branch of `ret` to reach
`fᵇ vᵇ alloc k(K) s` and `vᵇ` respectively. When observation ends at an ordinary value, λ-abstractions, `fix` and pairs representing addresses are already values.
For partial API applications and computation construction, consuming one known λ per supplied argument reaches the next λ.
Below we show that the three heap operations correspond to `Give`.

### 8.2 Reference representation and occurrence provenance

Fix a finite source execution in one region `ρ`, with local history `J`. Let `Kⱼ` be the continuation sequence just before time `j`
and `Vⱼ` the unevaluated term supplied at an allocation or write. If `J[r] = R(i)`, then `Give` receives `V_src(J,r)`.
Indeed, immediately after each event each cell holds its most recently stored term. Allocation adds one cell, a write replaces just one,
and reads and other moves leave the heap unchanged. For inner regions use §5.1.

**Two environments.** The following environments are used only in the proof. Choose both anew for each region.

* Assign a distinct color `c` identifying the position of each occurrence of an address from another region in the entry term.
  Let `χ(c)` be any closed Church pair `λf.f p q` corresponding to that occurrence. Colors travel with terms; duplication copies the same color.
  Store colored terms in the heap too. Colors do not affect reduction conditions. On entering an inner region, save the original colors and assign a fresh color per occurrence.
  On return restore the original color (including absence of color) for each such color. Newly allocated results are uncolored.
  Among root rules only allocation generates a new address. A read duplicates a term from the heap.
  Hence induction on steps from the empty heap shows that every address not originating at entry comes from an allocation within this segment.
* `Ξ` is a map with domain `{1,…,n}`. An entry `Ξ(u) = (i,g)` records the target address of search ID `u` and
  the very closed term `g` passed to that search. Write `|Ξ| = n` and use `Ξ ⊑ Ξ′` for graph inclusion.
  `Ξ·(i,g)` appends at position `n+1`. Equality of `g` need only be α-equivalence. The translation compares only IDs.

**Representation relation.** Write `p ∼Ξ e` when `p` results from translating the colored quiescent source term `e` as in §8.1 and replacing each address occurrence
by the rules below. We omit `χ` and the fixed finite source execution from the indices. All translated terms are erased,
and this relation itself requires no typing. The translation lemma of §6.2 guarantees typing for translations of public terms.

1. Replace an occurrence with entry color `c` by `χ(c)`. For an address in an inner region started and already retired during this execution,
   use any closed Church pair. By Theorem 1 these cannot be targets of `Rd,Wr` in the region under consideration.
2. For address `i` of `ρ`, use `R(I,x,k,m)` with `I ⊩ i`, `x ∼Ξ Vᵢ` and `k ∼Ξ Kᵢ`,
   requiring either `m = None` or `m = Some (U,g)` with `U ⊩ u, Ξ(u) = (i,g)`.
   Call `T(I,x,k)` with the same `I,x,k` the start function of `i`. `T` is independent of `m`.
3. `k ∼Ξ K` means that each `fᵇ` in `k(K)` of §8.1 is built from a representation of the corresponding `f`.
   Define position representations similarly for each entry in §8.1, with the state's history representing the prefix of `J` so far and its bound representing `|Ξ|`.
   Numbers and finite sequences agree by `⊩` of §7.1; other expressions agree up to α-equivalence after expanding abbreviations.

`Vᵢ,Kᵢ` are closed with respect to term variables: positions in §4.1 never enter a λ, and the elements of `K` and the stored terms
are typed in the empty term variable context. Any addresses of `ρ` in them existed immediately before allocation, hence are below `i`.
Thus we can define rule 2 by strong induction on addresses,
and at each stage rules 1 and 3 and term translation by induction on syntax and sequences. Compare `T` as a finite `fix` expression without unfolding it.
No condition recursively inspects `g`. When calling `g` later, we use the premises from the side that constructed that same expression.

**Specifying occurrences.** For each address position `o`, a representation derivation specifies the pair `p[o]` inserted there.
Here `o` is a sequence of child indices in the source syntax tree, including continuation sequence indices and position component indices. Do not descend into the pair.
Write `p ∼Ξ[e; o ↦ d]` if some derivation of `p ∼Ξ e` gives `p[o] = d`.
Use a single derivation for multiple specifications. We need the following three properties.

* **Extension.** If `Ξ ⊑ Ξ′`, then `∼Ξ′` holds for the same terms and specifications. ID lookups in rule 2 are unchanged,
  and we can use induction on smaller addresses for initial terms and continuations. Rule 1 is independent of `Ξ` and rule 3 follows componentwise.
  For positions with state update only the bound field to `|Ξ′|`.
* **Substitution.** If `p ∼Ξ e` and `q ∼Ξ v`, then `p[q/y] ∼Ξ e[v/y]`. Occurrences remaining in the body retain the pairs of `p`;
  each copy introduced by substitution retains the pairs of `q`. Induct on the structure of `e`. Replace `y` by `q`,
  leave other variables and closed constants alone and note that address pairs are closed. Rename under abstraction and use induction on both sides of an application.
  This exhausts erased syntax. In particular, `k ∼Ξ K` and `q ∼Ξ v` imply that `k q s` represents `Give(v,K)`,
  preserving specifications for both `K` and `v`. If `K` is nonempty the next β-step transfers them to `f v` and the remaining sequence.
* **Region entry and exit.** At inner entry assign a fresh color per occurrence and map it to the current pair in the inner `χ`.
  If the inner return term is represented relative to this `χ`, each entry-derived occurrence has the specified pair.
  Restoring inner colors to the original entry occurrences lets us reuse the outer derivations for them unchanged.
  All newly generated inner pairs now belong to retired regions, so use rule 1. We thus obtain a representation of the return term without changing the outer `Ξ`.
  This property is an implication assuming a representation of the return term. Induction in §8.4 supplies that premise. □

**Provenance lemma.** When `J[t]` is `W(i)` or `R(i)`, a backward sequence of occurrences leads from the target address immediately before the operation
to the result position of `Give(i,Kᵢ)` just after `A(i)`. Ordering the segments of this sequence that pass through the heap of `ρ`
chronologically gives a candidate in `plans(J,i,t)`.

**Proof.** Trace the position sequence of §8.1 backward. For term β return to the source position described by substitution. For `fix`,
return from either copy of `f` in `f (fix f)` to the original `f`. For 0-step moves and processing `Give`, return to the corresponding component.
An occurrence in the continuation sequence after an operation goes back to the preceding continuation sequence. The write result `()` has no occurrences.
For an allocation result, freshness forces the allocation to be `A(i)` and we stop. Inside the result of a read `r`,
return to the same position in the stored term `V_w` at `w = src(J,r)` and record `(w,r)`. On tracing back from an inner exit,
if the occurrence is in the return term, go back to the entry position designated by its color, since the inner region cannot generate addresses of `ρ`.
For a waiting argument or continuation, return to the same position just before entry.
Each move decreases the index in the finite position sequence, which counts even 0-step moves. Since entry contains no address of `ρ`, we must stop at `A(i)`.
A move back through the heap goes from just after `r` to just before `w`, so the next pair recorded has right endpoint below `w`.
Since the stored term contains `i`, we have `i < w`; the first `r` is also below `t`. Completeness of enumeration (§7.1) gives the result. □

### 8.3 Search lemma

For every completed immediate child `runST` of the source region, assume that for any assignment of entry colors and pairs,
its translation reaches the corresponding return term in finitely many steps. Induction on nesting in §8.4 discharges this assumption.

**Search lemma.** Let `J[t] ∈ {W(i),R(i)}`. For arbitrary `χ,Ξ`, any start function `T` of `i` under `Ξ`,
any closed term `g` and `t ≤ l ≤ length J`, the term `find i T (J≤l) t g |Ξ|` reaches the following term for some
`Ξ′ ⊒ Ξ·(i,g)`. Numeric and sequence arguments and results denote arbitrary input representations and the resulting output representations.
For example, when `r ≤ l`, the notation `J≤r` includes the expression truncating the input `J≤l` to `r` entries.
The conclusion includes no reduction inside `g`.

```text
J[t] = W(i)  ⇒  (π₁ g) v |Ξ′|  with v ∼Ξ′ Vₜ
J[t] = R(i)  ⇒  (π₂ g) f |Ξ′|  with f ∼Ξ′ Kₜ
```

**Proof.** Fix the finite source execution and use strong induction on `t`, keeping all inputs above universally quantified.
Set `u = |Ξ|+1`, `Ξ₁ = Ξ·(i,g)` and `J₀ = J≤l`. Since `i < t`, the case `t = 1` is vacuous.

**Running one candidate.** Fix `P ∈ plans(J₀,i,t)` and any closed term `F`. Writing `T = T(I,x,k)`,
the unfolding of §7.2 takes the candidate's starting term to the following:

```text
d = R(I,x,k,Some (u,g))
k d (J≤i, u, Seek(J₀,t,u,P,F))
```

By extension, `x ∼Ξ₁ Vᵢ, k ∼Ξ₁ Kᵢ`, and `Ξ₁(u) = (i,g)`. Thus this represents the source position
`Give(i,Kᵢ)` just after `A(i)`, and we can specify `d` for the single occurrence in the result.

Maintain the following three conditions at each position, where `j₀` counts local operations completed so far:

```text
Ξ₁ ⊑ Ψ,  the current position represents the same source position under Ψ
s = (J≤j₀, |Ψ|, Seek(J₀,t,u,Q,F))
Q is the unprocessed suffix of P; every (w,r) ∈ Q satisfies j₀ < w < r < t
```

Count each complete inner execution within the segment as one move. Induct on the remaining length of the source position sequence to the target.
In each case below we show that finitely many steps lead from the current position to a representation of a later position or to the target.

1. **Other than local operations.** For ordinary term β, `fix`, 0-step moves and `Give` with nonempty sequence in §8.1,
   use substitution from §8.2. For an inner execution, assign each entry occurrence its current pair and use the initial assumption and the region entry and exit property.
   In each case `Ψ,s` stay unchanged. An empty-sequence `Give` ends this region, so cannot occur before `t` in the same region.
2. **Unspecified allocation or write.** Let the next operation be `j = j₀+1 < t`, with `Q` empty or the first pair's left endpoint greater than `j`.
   For `A(j)` build `Tⱼ = T(j,xⱼ,kⱼ)` from `xⱼ ∼Ψ Vⱼ, kⱼ ∼Ψ Kⱼ`. The ordinary branch of `store`
   passes the updated state to `Tⱼ None`. Section 7.2 gives a representation of `Give(j,Kⱼ)`.
   For `W(b)` apply `sel₂` to the target pair to select `write`. The ordinary branch of `store` passes the updated state to `kⱼ ()ᵇ`,
   representing `Give((),Kⱼ)`. In both cases only `j₀` changes to `j` in the invariant.
3. **Read.** Let `j = j₀+1 < t, J[j] = R(b)`. Every left endpoint in `Q` is a store, hence differs from `j`.
   Let `x_b,T_b` be the initial term and start function of the `read` selected by `sel₁`, and let `f ∼Ψ Kⱼ` be the current continuation.
   Set `s⁺ = s + R(b)` and `w = src(J,j)`. If `w = b`, then `f x_b s⁺` suffices by `x_b ∼Ψ V_b`.
   Otherwise `J[w] = W(b), b < w < j`, and `J≤j₀` includes `w`. Apply induction to the following term:

   ```text
   g₁ = ⟨λv n′. f v (s⁺[n′]), –⟩
   find b T_b (J≤j₀) w g₁ |Ψ|  ↠  (π₁ g₁) v |Ψ′|  ↠  f v (s⁺[|Ψ′|])
   ```

   We obtain `Ψ′ ⊒ Ψ·(b,g₁)` and `v ∼Ψ′ V_w`. By extension the saved `f` satisfies `f ∼Ψ′ Kⱼ`.
   Since `V_w` is the original read result, the last term represents `Give(V_w,Kⱼ)` under `Ψ′`. The count `j₀` advances to `j`,
   preserving `u,Q,F` in the mode and `Ψ′(u) = (i,g)`.
4. **Designated path.** Let `Q = (w,r)::Q′, w = j₀+1`. For some `b` we have `J[r] = R(b)` and
   `src(J,r) = w`, so `J[w]` is `A(b)` or `W(b)`. In the former case `b = w`;
   use `T_b` just constructed by the same expression as in case 2. In the latter use the `T_b` of the target pair.
   Both are start functions of `b` under `Ψ`. Write `v ∼Ψ V_w` for the term received by `store` for storage.
   Since `b ≤ w < r < t ≤ l`, even though the original trial has not yet reached `r`, we can pass `J₀`
   and apply induction to target `r`.

   ```text
   g₂ = ⟨–, λf n′. f v (J≤r, n′, Seek(J₀,t,u,Q′,F))⟩
   find b T_b J₀ r g₂ |Ψ|  ↠  (π₂ g₂) f |Ψ′|
                            ↠  f v (J≤r, |Ψ′|, Seek(J₀,t,u,Q′,F))
   ```

   We obtain `Ψ′ ⊒ Ψ·(b,g₂)` and `f ∼Ψ′ Kᵣ`. By extension the same saved `v` represents `V_w` even under `Ψ′`.
   Thus the last term represents `Give(V_w,Kᵣ)`. The count `j₀` advances to `r`; strict inequalities put every left endpoint in `Q′`
   after `r`. We also retain `Ψ′(u) = (i,g)`.

Each move above advances the index in the source position sequence. Only the subsearches in cases 3 and 4 go back in that sequence,
and their respective targets `w,r` are below `t`. Thus we reach `Wr` or `Rd` just before `t` in finitely many steps.
Now `j₀ = t−1`, so the three conditions imply `Q = []`. If the target mark is `None` or its ID differs from `u`,
we reach `F` by §7.4. If it matches, rule 2 and `Ψ(u) = (i,g)` imply that the term held by the mark is `g` itself.
Thus the current stored term for a write or the current continuation for a read gives the lemma's conclusion with `Ξ′ = Ψ`.
We have now shown that every candidate reaches the failure term or a correct result in finitely many steps.

**A successful candidate.** Choose the candidate supplied by the provenance lemma of §8.2. Read the backward occurrence sequence forward,
jumping for each `(w,r)` directly from just before `w` to just after `r`. Strengthen the induction above with the condition that the current designated occurrence `o` carries `d`.
We established the initial condition at `Give(i,Kᵢ)`.

* In case 1 use substitution for term β, duplication of the same `f` for `fix` and transport of the same subterm for other moves.
  Thus `d` remains on the copy chosen by the provenance sequence. For an inner execution we assigned `d` to the entry color of the occurrence,
  so the corresponding occurrence in the return term carries `d` too. A component waiting outside remains unchanged.
* In case 2 the new address differs from `i`, and the write result also contains no `i`. Provenance passes through `Kⱼ`, retaining the same `kⱼ`.
  In case 3 provenance again passes through `Kⱼ`. If it passed through the read result, the candidate would contain `(src(J,j),j)` and case 4
  would have skipped this position. The `f` in case 3 is the saved `f`, not one returned by a subsearch.
* In case 4 the designated occurrence lies in `V_w`. The function `g₂` places the corresponding `v` unchanged in the argument of `f`.
  Thus `d` remains at the same spot in the result position of `Give`. We need no matching mark inside `f`.

Consequently the operand at the target is `d`, whose ID matches `u`. This candidate must succeed.

**Consuming the candidate list.** Let `c` be the fold function of §7.3. By `B` in §7.1, if the remaining list is `P::ps`,
the fold reaches `c p F` with `p ⊩ P, F ∈ B(ps,c,Ωa)`. On failure, as proved above, we reach the very term `F`, taking neither state nor result
as an argument. The next `c` uses the original `T,g,u,J₀`, so we can restart the proof at `Ξ₁`.
No extension from a failed branch is merged into `Ξ₁`. By induction on the number of candidates preceding the successful one,
either an earlier candidate reaches a correct result or this one succeeds. We never reach the base `Ωa`. □

### 8.4 Ordinary execution and convergence

**Finite prefix lemma.** In the erased source execution take any finite segment starting at entry to a `runST p` and ending at exit
or at any intermediate point. Let `n` be its length including the entry step and excluding the 0-step moves of §8.1.
Assign arbitrary closed Church pairs to entry address occurrences and let `p′` be the resulting translation of `p`.
Then from `h p′` there is a finite head reduction of `m ≥ n` steps whose endpoint satisfies the following conditions:

* If the region has exited, the endpoint represents the return term under some `Ξ`. In particular, it preserves the entry color correspondence.
* If this region is the innermost one executing, the endpoint represents the current position under some `Ξ`, with state `(J,|Ξ|,Main)`.
* If an inner region is executing, the endpoint is the endpoint of that inner segment with the translated argument sequence suspended at entry appended.
  Repeat this condition down to the innermost region. At each suspended position the state and continuation remain as at inner entry.

**Proof.** Let `d` be the maximum number of regions open simultaneously within the segment, including the region itself. Quantify over all segments, entry colors
and pair assignments and induct on `d ≥ 1`. Each immediate child segment has a maximum, counting from that child itself,
of at most `d−1`. Thus the first conclusion applies to every completed immediate child segment, satisfying the assumption of §8.3.
At `d = 1` the assumption is vacuous. Regardless of how often a search replays a segment, we may choose the entry pairs afresh each time.
The induction measure concerns the source segment and does not count search depth on the translated side.

One step from `h p′` gives `p′ alloc ret ([],0,Main)`. Because no address of the fresh region occurs at entry, this
represents `X(p,[])` with `Ξ = ∅`. Then compose the following moves in order along the position sequence, treating each immediate child segment as one unit.
At the same time show that the translated length of each move is at least the corresponding number of source root steps.

1. Term β and `fix` correspond step for step. Each 0-step row of §8.1 corresponds to finitely many β-steps,
   and processing `Give(v,f::K)` takes one β-step. In each case substitution and syntactic transport from §8.2 let us reuse the same `Ξ`.
2. In `Main` neither a target nor a path directive applies. As in case 2 of §8.3, allocation and writing
   pass the updated state to `start None` or `k ()ᵇ`, reaching `Give` with `Ξ` unchanged.
   As in case 3, a read uses the initial term or applies the search lemma to the last write `w < j`.
   In the latter case take `l = j−1` and use the start function from the target pair and the current `Ξ`. Under the resulting `Ξ′`,
   both the saved continuation and returned term are represented, so we reach `Give` in `Main` with the bound changed to `|Ξ′|`.
   Each of the three operations takes at least one step to apply the allocation function or project a pair.
   This search and case 3 of §8.3 select the first component for writes. The subsearch of case 4 in §8.3 selects the second component for reads.
   Neither evaluates `–`.
3. Suppose we enter `runST p₀` at an ordinary evaluation position. An erased ordinary evaluation context consists of term arguments to the right of the hole.
   On the translated side retain those arguments on the right, plus the extra arguments in the table of §8.1 for that position. The reduction sequence given by induction
   runs with all these arguments appended in the same number of steps. If the immediate child region has exited, region entry and exit (§8.2) give a representation under the same outer `Ξ`
   of the position with the return term in the hole. Otherwise we are at the end of the segment and obtain the third conclusion.
   In both cases induction gives the lower bound on steps for that segment.
4. If the region exits, at the final `Give(v,[])` the reduction `ret v′ (J,|Ξ|,Main) ↠ v′` is a nonempty finite sequence.
   Since `v′ ∼Ξ v`, the first conclusion follows. We do not evaluate `v′` itself here.

Each move shortens the remaining position sequence. Even when stopping partway, summing lengths up to that point yields the second or third conclusion.
This completes the induction. □

**Equivalence of convergence.** At the outermost level of a closed public term `p : Unit`, apply the same composition to ordinary term β, `fix` and each `runST` segment.
Every address appearing at the outermost level is retired, so we can reuse the corresponding closed pair unchanged.
For a finite converging sequence, every segment completes and by §8.1 the representation of the last ordinary value reaches a value in finitely many steps.
Conversely, if the source does not converge, Theorem 1 and §§5.1 and 6.1 give an infinite erased sequence with name choices fixed.
For every natural number `n`, applying the composition above to its first `n` steps gives a finite translated sequence of length at least `n`.
If the translation reached a value in `m` steps, determinism and irreducibility of values would preclude a sequence of length `m+1`, a contradiction.
Returning to both typed sides by §6.1 therefore gives `p ⇓ ⇔ pᵇ ⇓`. □

### 8.5 Preservation of contextual equivalence

Take an arbitrary closed old type `A`, closed old terms `e ≈Ffix f : A` and public context `z:A ⊢ C : Unit`.
By §6.2 we can use the same old context `Cᵇ` for both. Thus

```text
C[e/z] ⇓  ⇔  Cᵇ[e/z] ⇓  ⇔  Cᵇ[f/z] ⇓  ⇔  C[f/z] ⇓
```

The outer equivalences follow from §8.4. Only the middle one uses the old-language hypothesis. This proves Theorem 3. □

**Proof of Corollary 4.** For a closed `FST` term `p` of old type `A`, take the closed `Ffix` term `q ≔ pᵇ : A`.
In any public observation context `C`, translating `C[p/z]` and `C[pᵇ/z]` gives `Cᵇ[pᵇ/z]` in both cases because translation is the identity on old terms.
Thus §8.4 yields `p ≈FST q`. We claim no preservation of computational cost or sharing under replay. □

## 9. Related work

* Figures 2 and 3 and Theorem 1.1 of [Timany et al., POPL 2018](https://cs.au.dk/~timany/publications/files/2018_POPL_st_monad.pdf)
  address individual contextual equations, refinements and state independence in a call-by-value system. We give each region its own heap
  and also handle call-by-name continuations that do not demand their results.
* [Jacobs, Devriese and Timany, OOPSLA 2022](https://cs.au.dk/~timany/publications/files/2022-oopsla-purity-of-ST.pdf)
  distinguish in §§1 and 8 between back-translation to state passing and recovering a syntactically well-typed context from its result.
  Their full abstraction theorem takes a simply typed call-by-value language with recursion as its source. Adding System F polymorphism to the source as well
  is an open question in their §8. Here we replay continuations under call by name without embedding cell contents into a common type.
* [Koppel, Scherer and Solar-Lezama, ICFP 2018](https://doi.org/10.1145/3236771) replay past executions to handle
  delimited continuations. We replay the continuation received at cell allocation. In particular, §8.3 shows that
  even when the reference itself has been stored and read, recursion targeting only operations before the target time suffices.
