import Languages.SystemFC.LocalState.Lifetime.RetireEvidence

/-! Paper proof §6.3, `exit`. Locations in the returned term retain type annotations after exit.
Use `retiredLocTy` for locations of that region and the remaining declarations for other
regions. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (CoreRules appHas tabsHas tappHas cappHas castHas varHas)
variable {g : WithPrelude source} {n u m d : Nat} {Γ : Env ops n u m}
  {W : World ops} {A B : Ty ops n} (r : Nat)

private def Retyped (g : WithPrelude source) (r : Nat) (W : World ops) (d : Nat) :
    Judgment ops → Prop
  | .has Γ e A => plain W d e → Holds g (.has (retireEnv r Γ) (retire r e) (retire r A))
  | _ => True

private theorem transport {x y : Tm ops n u m} (h : Holds g (.has Γ y A))
    (e : retire r x = y) : Holds g (.has Γ (retire r x) A) := e.symm ▸ h

private theorem coreTerm (wf : PreservationReq g) :
    IC.Cases (rules g) (IC.collect (typing (env := globals g))) (Retyped g r W d) := by
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro p
  case tmVar =>
    rename_i Γ i
    have a := varHas (retireValid r (ps (0 : Fin 1))) i
    rw [(retireLookups r Γ).2.2 i] at a
    exact a
  case tmAbs =>
    have h := ih (0 : Fin 1) (plain_scope.mp (p false))
    simp only [fn,bin,retireApp,retireConstant]
    exact transport r (lamHas h) (by retireChildren)
  case tmApp =>
    have f := ih (0 : Fin 2) (plain_scope.mp (p true))
    simp only [fn,bin,retireApp,retireConstant] at f
    exact transport r (appHas f (ih (1 : Fin 2) (plain_scope.mp (p false)))) (by retireChildren)
  case tmTAbs =>
    rw [retireAll]
    exact transport r (tabsHas (ih (0 : Fin 1) (plain_scope.mp (p ())))) (by retireChildren)
  case tmTApp =>
    have f := ih (0 : Fin 2) (plain_scope.mp (p true))
    rw [retireAll] at f
    rw [retireInst]
    exact transport r (tappHas f (retireKind r (ps (1 : Fin 2)))) (by retireChildren)
  case tmCAbs =>
    have h := ih (0 : Fin 1) (plain_scope.mp (p (.inr ())))
    simp only [propTy,bin,retireApp,retireConstant]
    exact transport r (CoreRules.apply ⟨.tmCAbs _ _ _ _ _ _ _ _ _ _,⟨rfl⟩⟩
      (Fin.cases h (fun i => nomatch i))) (by retireChildren)
  case tmCApp =>
    have f := ih (0 : Fin 2) (plain_scope.mp (p true))
    simp only [propTy,bin,retireApp,retireConstant] at f
    exact transport r (cappHas f (retireCo r (ps (1 : Fin 2)))) (by retireChildren)
  case tmData =>
    rename_i decl
    have k := ((wellFormed.mp wf).2.1 _ _ _ _ _ _ decl).1
    rw [retireTyRename,retireFixed r k (fun _ _ mem => nomatch mem)]
    exact transport r (CoreRules.apply ⟨.tmData _ _ _ _ _ _ _ _ _ _ decl,⟨rfl⟩⟩
      (Fin.cases (retireValid r (ps (0 : Fin 1))) (fun i => nomatch i)))
      (by exact congrArg (Tree.node _) (funext fun i => nomatch i))
  case tmCase =>
    rename_i z l Γ ks b c d ds ts rhs A x a side
    refine transport r (CoreRules.apply ⟨.tmCase _ _ _ z l _ ks b c d ds
      (fun i => retire r (ts i)) (fun i => retire r (rhs i)) _ (retire r x) a side,⟨rfl⟩⟩ ?_)
      (by retireChildren)
    rintro (i|i)
    · have h := ih (.inl (0 : Fin 2)) (plain_scope.mp (p (.inl false)))
      rw [retireApps] at h
      exact Fin.cases h (Fin.cases (retireKind r (ps (.inl (1 : Fin 2)))) (fun j => nomatch j)) i
    · have h := ih (.inr i) (plain_scope.mp (p (.inr i)))
      rw [retireBranch r (side.2 i).2,retireTyRename] at h
      exact h
  case tmCast =>
    exact transport r (castHas (ih (0 : Fin 2) (plain_scope.mp (p true)))
      (retireCo r (ps (1 : Fin 2)))) (by retireChildren)
  case tmContra =>
    rename_i γ A h j ne
    have q := retireCo r (ps (0 : Fin 2))
    rw [retireConstant,retireConstant] at q
    refine transport r (CoreRules.apply ⟨.tmContra _ _ _ _ (retire r γ) _ h j ne,⟨rfl⟩⟩
      (Fin.cases q (Fin.cases (retireKind r (ps (1 : Fin 2))) (fun i => nomatch i)))) ?_
    apply congrArg (Tree.node _)
    funext i
    cases i
    · exact retire_scope ..
    · exact (retire_scope r _ _).trans (congrArg (fun x => inScope x _) (retireRename r _ γ))

theorem retireLoc (t i : Nat) (A : Ty ops n) :
    retire r (loc (u := u) (m := m) (.live t) i A) =
      loc (if t = r then .retired t else .live t) i (retire r A) := by retireChildren

theorem retireTerm {x} (wf : PreservationReq g) (a : Holds g (.has Γ x A)) (p : plain W d x) :
    Holds g (.has (retireEnv r Γ) (retire r x) (retire r A)) := by
  suffices cases : IC.Cases (rules g) (rules g) (Retyped g r W d) from cases.derive a p
  refine staticCases (coreTerm r wf) ?_
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro safe
  case runTy => exact False.elim safe
  case primTy =>
    rename_i op
    rw [retireTyRename,retireFixed r (schemeKind g op) (fun _ _ mem => nomatch mem)]
    exact transport r (.apply (.inr (.inl ⟨.primTy _ _ _ _ op,⟨rfl⟩⟩))
      (Fin.cases (retireValid r (ps (0 : Fin 1))) (fun i => nomatch i)))
      (by exact congrArg (Tree.node _) (funext fun i => nomatch i))
  case locTy =>
    rename_i i _ _ _ Γ t ts mem
    have k := retireKind r (ps (0 : Fin 1))
    rw [retireLoc]
    simp only [stref,bin,retireApp,retireConstant]
    split
    · subst t
      rw [retireSelf]
      exact .apply (.inr (.inl ⟨.retiredLocTy _ _ _ _ _ _ _,⟨rfl⟩⟩)) (Fin.cases k (fun j => nomatch j))
    · rename_i ne
      rw [retireRegion r t ne]
      exact locHas i (retireMember r ne mem) k
  case retiredLocTy =>
    simp only [stref,bin,retireApp,retireConstant]
    exact transport r (.apply (.inr (.inl ⟨.retiredLocTy _ _ _ _ _ _ _,⟨rfl⟩⟩))
      (Fin.cases (retireKind r (ps (0 : Fin 1))) (fun i => nomatch i))) (by retireChildren)
  case getTy =>
    have h := ih (0 : Fin 1) (plain_scope.mp (safe (.inr ())))
    simp only [st,stref,bin,retireApp,retireConstant] at h ⊢
    exact transport r (getHas h) (by retireChildren)
  case setTy =>
    have h := ih (0 : Fin 2) (plain_scope.mp (safe (.inr true)))
    simp only [st,stref,bin,retireApp,retireConstant] at h ⊢
    exact transport r (setHas h (ih (1 : Fin 2) (plain_scope.mp (safe (.inr false)))))
      (by retireChildren)
  case seqTy =>
    exact transport r (seqHas (ih (0 : Fin 2) (plain_scope.mp (safe true)))
      (ih (1 : Fin 2) (plain_scope.mp (safe false)))) (by retireChildren)

theorem exitPreserves {h : Heap ops n u m} {x} (wf : PreservationReq g)
    (a : Holds g (.has Γ (closeRun r (h,ret (region (.live r)) A x)) B))
    (p : plain W d x) : Holds g (.has Γ (retire r x) B) := by
  obtain ⟨exec,k⟩ := runInv a
  obtain ⟨heap,action⟩ := execInv exec
  obtain ⟨eq,v,_⟩ := retInv action
  obtain ⟨_,_,rfl⟩ := Base.binInj eq
  have t := retireTerm r wf v p
  rw [retireOwn,retireEnvFixed r (validOfKind k) heap.1,retireFixed r k heap.1] at t
  exact t

end Languages.SystemFC.WithST
