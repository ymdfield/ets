import Languages.SystemFC.LocalState.Lifetime.RetireEnv

/-! Type formation and equality in the context after region exit. Only arguments change for global
axioms. The same transformation applies to internal state and result projections of `ST`. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open Base (CoreRules validTy validCo validTm kindVar kindConst kindApp kindAll
  coVar coSub coRefl coSym coTrans coPhantom coAll coTyCon coFamily coApp coNth)
variable {g : WithPrelude source} {n u m : Nat} {Γ : Env ops n u m} (r : Nat)

private def Formation (g : WithPrelude source) (r : Nat) : Judgment ops → Prop
  | .valid Γ => Holds g (.valid (retireEnv r Γ))
  | .kind Γ A k => Holds g (.kind (retireEnv r Γ) (retire r A) k)
  | _ => True

private theorem formationCases : IC.Cases (rules g) (rules g) (Formation g r) := by
  refine staticCases ?_ ?_
  · rintro j ⟨a,b⟩ ps ih
    cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
    all_goals simp only [Formation,retireEnv,retireApp,retireAll,retireConstant,retireFamily]
    case ctxEmpty => exact Base.validEmpty
    case ctxM => exact validTm (ih (0 : Fin 1))
    case ctxT => exact validTy (ih (0 : Fin 1)) _
    case ctxC =>
      have h := ih (0 : Fin 1)
      change Holds g (.kind _ _ _) at h
      simp only [propTy,bin,retireApp,retireConstant] at h
      exact validCo h
    case tyVar =>
      rename_i Γ i
      have h := kindVar (ih (0 : Fin 1)) i
      rw [(retireLookups r Γ).1] at h
      exact h
    case tyConst => exact kindConst (ih (0 : Fin 1)) (by assumption)
    case tyApp => exact kindApp (ih (0 : Fin 2)) (ih (1 : Fin 2))
    case tyForall => exact kindAll (ih (0 : Fin 1))
    case tyFam =>
      rename_i decl
      refine CoreRules.apply ⟨.tyFam _ _ _ _ _ _ _ _ _ decl,⟨rfl⟩⟩ ?_
      rintro (i|i)
      · exact Fin.cases (ih (.inl (0 : Fin 1))) (fun j => nomatch j) i
      · exact ih (.inr i)
  · rintro j ⟨a,b⟩ ps ih
    cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
    all_goals simp only [Formation]
    case retiredTy =>
      exact .apply (.inr (.inl ⟨.retiredTy _ _ _ _ _,⟨rfl⟩⟩))
        (Fin.cases (ih (0 : Fin 1)) (fun i => nomatch i))
    case regionTy =>
      rename_i t ts mem
      by_cases ne : t = r
      · subst t
        rw [retireSelf]
        exact .apply (.inr (.inl ⟨.retiredTy _ _ _ _ _,⟨rfl⟩⟩))
          (Fin.cases (ih (0 : Fin 1)) (fun i => nomatch i))
      rw [retireRegion r _ ne]
      exact liveKind (ih (0 : Fin 1)) (fun bad => bad _ _ (retireMember r ne mem))
    case ctxRegion =>
      rename_i n u m Γ t ts fresh
      have ok := ih (.inl (0 : Fin 1))
      by_cases ne : t = r
      · subst t; rw [retireOwn]; exact ok
      rw [retireOther r ne]
      refine .apply (.inr (.inl ⟨.ctxRegion _ _ _ _ _ _ _ (retireUnused r fresh),⟨rfl⟩⟩)) ?_
      rintro (i|i)
      · exact Fin.cases ok (fun j => nomatch j) i
      have a := ih (.inr i)
      change Holds g (.kind _ _ _) at a
      rw [retireOther r ne] at a
      have eq : (fun i : Fin 0 => retire r (Fin.elim0 (α := Ty ops n) i)) =
          (Fin.elim0 : Fin 0 → Ty ops n) := funext fun i => nomatch i
      rw [eq] at a
      exact a

theorem retireValid (ok : Holds g (.valid Γ)) : Holds g (.valid (retireEnv r Γ)) :=
  (formationCases (g := g) r).derive ok

theorem retireKind {A k} (a : Holds g (.kind Γ A k)) :
    Holds g (.kind (retireEnv r Γ) (retire r A) k) := (formationCases (g := g) r).derive a

private def Evidence (g : WithPrelude source) (r : Nat) : Judgment ops → Prop
  | .coEq Γ γ role A B =>
    Holds g (.coEq (retireEnv r Γ) (retire r γ) role (retire r A) (retire r B))
  | _ => True

private theorem transport {γ δ : Co ops n u} {role A B} (h : Holds g (.coEq Γ δ role A B))
    (e : retire r γ = δ) : Holds g (.coEq Γ (retire r γ) role A B) := e.symm ▸ h

scoped macro "retireChildren" : tactic => `(tactic| (
  apply congrArg (Tree.node _)
  funext j
  first | exact retire_scope ..
        | (cases j <;> first | exact retire_scope .. | (cases ‹Bool› <;> exact retire_scope ..))))

private theorem coreEvidence :
    IC.Cases (rules g) (IC.collect (typing (env := globals g))) (Evidence g r) := by
  rintro j ⟨a,b⟩ ps ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals simp only [Evidence,retireApps,retireApp,retireAll,retireFamily,retireInst]
  case coVar =>
    rename_i Γ i
    have h := coVar (retireValid r (ps (0 : Fin 1))) i
    rw [(retireLookups r Γ).2.1 i] at h
    exact h
  case coSub => exact transport r (coSub (ih (0 : Fin 1))) (by retireChildren)
  case coSym => exact transport r (coSym (ih (0 : Fin 1))) (by retireChildren)
  case coTrans => exact transport r (coTrans (ih (0 : Fin 2)) (ih (1 : Fin 2))) (by retireChildren)
  case coRefl => exact transport r (coRefl (retireKind r (ps (0 : Fin 1)))) (by retireChildren)
  case coPhantom =>
    exact transport r (coPhantom (retireKind r (ps (0 : Fin 2))) (retireKind r (ps (1 : Fin 2))))
      (by retireChildren)
  case coAxiom =>
    rename_i l ks q n u m Γ a ts decl
    obtain ⟨⟨_,q⟩,_,e⟩ := Option.map_eq_some_iff.mp decl
    cases e
    simp only [retireSubst,retire_public]
    refine transport r (CoreRules.apply
      ⟨.coAxiom l _ _ _ _ _ _ a (fun i => retire r (ts i)) decl,⟨rfl⟩⟩ ?_) (by retireChildren)
    rintro (i|i)
    · exact Fin.cases (retireValid r (ps (.inl (0 : Fin 1)))) (fun j => nomatch j) i
    · exact retireKind r (ps (.inr i))
  case coTyCon =>
    rename_i h gs xs ys k roles
    have x := retireKind r (ps (.inl (0 : Fin 2)))
    have y := retireKind r (ps (.inl (1 : Fin 2)))
    rw [retireApps] at x y
    refine transport r (coTyCon (gs := fun i => retire r (gs i)) roles x y (fun i => ih (.inr i))) ?_
    apply congrArg (Tree.node _)
    funext j
    cases j with
    | inr => exact retire_scope ..
    | inl => exact (retire_scope r h _).trans (congrArg (fun x => inScope x _) (retireHead r h))
  case coFamily =>
    rename_i gs xs ys k
    have x := retireKind r (ps (.inl (0 : Fin 2)))
    have y := retireKind r (ps (.inl (1 : Fin 2)))
    rw [retireFamily] at x y
    exact transport r (coFamily (gs := fun i => retire r (gs i)) x y (fun i => ih (.inr i)))
      (by retireChildren)
  case coApp =>
    have x := retireKind r (ps (2 : Fin 4))
    have y := retireKind r (ps (3 : Fin 4))
    rw [retireApp] at x y
    exact transport r (coApp (ih (0 : Fin 4)) (ih (1 : Fin 4)) x y) (by retireChildren)
  case coAll =>
    exact transport r (coAll (ih (0 : Fin 3)) (retireKind r (ps (1 : Fin 3)))
      (retireKind r (ps (2 : Fin 3)))) (by retireChildren)
  case coNth =>
    rename_i cond
    have a := ih (0 : Fin 1)
    change Holds g (.coEq _ _ _ _ _) at a
    rw [retireApps,retireApps] at a
    exact transport r (coNth cond.1 cond.2 a _) (by retireChildren)
  case coLeft | coRight =>
    have a := ih (0 : Fin 3)
    change Holds g (.coEq _ _ _ _ _) at a
    rw [retireApp,retireApp] at a
    have x := retireKind r (ps (1 : Fin 3))
    have y := retireKind r (ps (2 : Fin 3))
    first
    | exact transport r (CoreRules.apply ⟨.coLeft _ _ _ _ _ _ _ _ _ _,⟨rfl⟩⟩
        (Fin.cases a (Fin.cases x (Fin.cases y (fun i => nomatch i))))) (by retireChildren)
    | exact transport r (CoreRules.apply ⟨.coRight _ _ _ _ _ _ _ _ _ _,⟨rfl⟩⟩
        (Fin.cases a (Fin.cases x (Fin.cases y (fun i => nomatch i))))) (by retireChildren)
  case coInst =>
    have a := ih (0 : Fin 2)
    change Holds g (.coEq _ _ _ _ _) at a
    rw [retireAll,retireAll] at a
    exact transport r (CoreRules.apply ⟨.coInst _ _ _ _ _ _ _ _ _ _,⟨rfl⟩⟩
      (Fin.cases a (Fin.cases (retireKind r (ps (1 : Fin 2))) (fun i => nomatch i)))) (by retireChildren)

theorem retireCo {γ role A B} (a : Holds g (.coEq Γ γ role A B)) :
    Holds g (.coEq (retireEnv r Γ) (retire r γ) role (retire r A) (retire r B)) := by
  suffices cases : IC.Cases (rules g) (rules g) (Evidence g r) from cases.derive a
  refine staticCases (coreEvidence r) ?_
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    have h := ih (0 : Fin 1)
    change Holds g (.coEq _ _ _ _ _) at h
    simp only [st,bin,retireApp,retireConstant] at h
    first | exact transport r (stateEq h) (by retireChildren)
          | exact transport r (resultEq h) (by retireChildren)

end Languages.SystemFC.WithST
