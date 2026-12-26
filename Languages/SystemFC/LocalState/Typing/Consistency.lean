import Languages.SystemFC.LocalState.Typing.Static
import Languages.SystemFC.Safety.Rewriting.Completeness

/-! Compare state arguments of `ST` and `STRef` nominally by type rewriting. For `stateEq` and
`resultEq`, decompose rewrites without generating public equality evidence. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime Role Kind
variable {g : WithPrelude source} {n m : Nat} {s t A B : Ty ops n}

theorem joinState {h : TyConst ops} (decl : info (globals g) h = some (.arr star (.arr star star),[N,R]))
    (rigid : ∀ i, h ≠ newTy i) (good : ProgressReq g)
    (j : TypeJoin (globals g) (bin h s A) R (bin h t B)) :
    TypeJoin (globals g) s N t ∧ TypeJoin (globals g) A R B := by
  let xs : Fin 2 → Ty ops n := Fin.cases s (fun _ => A)
  let ys : Fin 2 → Ty ops n := Fin.cases t (fun _ => B)
  let rs : Fin 2 → Role := Fin.cases N (fun _ => R)
  have atHead : rolesAt (globals g) h rs := ⟨_,[],decl⟩
  have parts := TypeJoin.nth (xs := xs) (ys := ys) good j atHead rigid
  exact ⟨parts 0,parts 1⟩

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

omit good in
theorem ready : RewriteReady (globals g) := by
  refine rewriteReady (wellFormed.mp wf) ?_ (staticCases roleRedCases ?_)
  · rintro (a | a) <;> cases a
    exact fun i => nomatch i
  · rintro j ⟨rule,s⟩ _ _
    cases rule <;> rcases s with ⟨rfl⟩ <;> exact True.intro

theorem joinOfCoEq {Γ : Env ops n 0 m} {γ r}
    (h : Holds g (.coEq Γ γ r A B)) : TypeJoin (globals g) A r B := by
  suffices cases : IC.Cases (rules g) (rules g) (Joins (globals g)) from cases.derive h rfl
  refine staticCases (joinCases (ready wf) good) ?_
  rintro j ⟨rule,s⟩ _ ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    intro hu
    have parts := joinState (h := stHead) rfl (by intro i e; cases e) good (ih (0 : Fin 1) hu)
  case stateEq => exact parts.1
  case resultEq => exact parts.2

theorem nominalHeads {Γ : Env ops n 0 m} {h j : TyConst ops} {γ}
    (co : Holds g (.coEq Γ γ N (constant h) (constant j))) : h = j := by
  obtain ⟨_,l,r⟩ := joinOfCoEq wf good co
  exact Base.constInj ((l.constN good).symm.trans (r.constN good))

omit wf in
theorem regionFixed {r} (red : TypeRedSteps (globals g) (region r) N A) : A = region r := by
  have step {y : Ty ops n} (d : TypeRed (globals g) (region r) N y) : y = region r := by
    generalize e : (region r : Ty ops n) = t at d
    cases d with
    | refl => rfl
    | app | forallTy | tyFam => cases e
    | ax σ decl le =>
      rcases axiomHead good decl σ with ⟨_,_,_,_,_,hr,_⟩ | ⟨_,_,_,_,eq⟩
      · rw [hr] at le; simp [Role.Subrole] at le
      · cases e.trans eq
  replace red := red.chain
  induction red with
  | single d => exact step d
  | tail _ d ih => exact step (ih ▸ d)

omit wf in
theorem nominalRegions {r t : Region} (j : TypeJoin (globals g) (region (n := n) r) N (region t)) :
    r = t := by
  obtain ⟨_,l,h⟩ := j
  cases (Tree.node.inj ((regionFixed good l).symm.trans (regionFixed good h))).1
  rfl

end Languages.SystemFC.WithST
