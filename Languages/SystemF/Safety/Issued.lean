import Languages.SystemF.Composition

/-! Region ID supply. Even after opening a fresh region inside `run`, location IDs remaining in
outer continuations and heaps are smaller than the new supply counter. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding ST.Erased

def supply : ∀ i : Mode, Config i → Nat
  | .start, .inl _ => 0
  | .start, .inr (n,_) | .eval, (n,_) | .exec _, (n,_) => n

def Issued : ∀ i : Mode, Config i → Prop
  | .start, .inl _ => True
  | .start, .inr (n,e) | .eval, (n,e) => issued n e
  | .exec r, (n,h,e) => issued n (run r h e)

private theorem root_issued {i : Mode} {x y : Config i}
    (step : ST.Erased.Root WithST.dyn.Final i x y) (ok : Issued i x) :
    supply i x ≤ supply i y ∧ Issued i y := by
  cases step
  case eraseTypes e => exact ⟨Nat.le_refl _,issued.compile e⟩
  all_goals
    simp only [Issued,supply,caseUnit,caseBool,ret,bindM,newSTRef,readSTRef,writeSTRef,
      getRef,setRef,eqSTRef,update,issued.app,issued.lam,issued.run,issued.seq,issued.loc,
      issued.op,true_and,and_true,Nat.le_refl] at ok ⊢
  case unitCase => exact ok
  case boolCase => split <;> first | exact ok.1 | exact ok.2
  case enter => exact ⟨Nat.le_succ _,Nat.lt_succ_self _,(fun j => nomatch j),issued.mono ok (Nat.le_succ _)⟩
  case exit => exact ok.2.2
  case bindPure => exact ⟨ok.1,ok.2.1,ok.2.2.2,ok.2.2.1⟩
  case newRef =>
    refine ⟨ok.1,?_,ok.1⟩
    intro j
    cases j using Fin.lastCases with
    | cast i => rw [snoc_castSucc]; exact ok.2.1 i
    | last => rw [snoc_last]; exact ok.2.2
  case read => exact ⟨⟨trivial,fun j => nomatch j⟩,ok⟩
  case write => exact ⟨⟨⟨trivial,fun j => nomatch j⟩,ok.1⟩,ok.2⟩
  case get _ _ _ i _ => exact ⟨ok.1,ok.2.1,ok.2.1 i⟩
  case set =>
    refine ⟨ok.1,?_,ok.2.2.1.2⟩
    intro j; split
    · exact ok.2.2.2
    · exact ok.2.1 j
  case force => exact ok.2
  case modify n _ _ | modify' n _ _ =>
    have ref := issued.subst (k := 1) (s := Fin.elim0) ok.1 (fun j => nomatch j)
    have f := issued.subst (k := 1) (s := Fin.elim0) ok.2 (fun j => nomatch j)
    have v : issued n (Untyped.var (E := target) (0 : Fin 1)) := ⟨trivial,fun j => nomatch j⟩
    first | exact ⟨ok.1,ref,f,v⟩ | exact ⟨ok.1,⟨f,v⟩,ref,f,v⟩

private theorem frame_issued {i j : Mode} {x y : Config i} (f : ST.Erased.Frame i j)
    (ih : Issued i x → supply i x ≤ supply i y ∧ Issued i y)
    (ok : Issued j (ST.Erased.fill f x)) :
    supply j (ST.Erased.fill f x) ≤ supply j (ST.Erased.fill f y) ∧ Issued j (ST.Erased.fill f y) := by
  cases f <;> obtain ⟨n,x⟩ := x <;> obtain ⟨k,y⟩ := y
  all_goals
    simp only [ST.Erased.fill,Issued,supply,caseUnit,caseBool,bindM,readSTRef,writeSTRef,getRef,
      setRef,eqSTRef,issued.app,issued.run,issued.seq,issued.op,true_and] at ih ok ⊢
  case executing => exact ih ok
  case underRun => exact ih ok
  case ordinary =>
    obtain ⟨le,t⟩ := ih ok.2.2
    exact ⟨le,Nat.lt_of_lt_of_le ok.1 le,fun j => issued.mono (ok.2.1 j) le,t⟩
  case underBind =>
    obtain ⟨le,r,h,t⟩ := ih ⟨ok.1,ok.2.1,ok.2.2.1⟩
    exact ⟨le,r,h,t,issued.mono ok.2.2.2 le⟩
  case matchRead => exact ih ok
  case forceGet =>
    obtain ⟨le,t⟩ := ih ok.2.2.2
    exact ⟨le,Nat.lt_of_lt_of_le ok.1 le,fun j => issued.mono (ok.2.1 j) le,
      issued.mono ok.2.2.1 le,t⟩
  case forceSet =>
    obtain ⟨le,t⟩ := ih ok.2.2.1.2
    exact ⟨le,Nat.lt_of_lt_of_le ok.1 le,fun j => issued.mono (ok.2.1 j) le,
      ⟨issued.mono ok.2.2.1.1 le,t⟩,issued.mono ok.2.2.2 le⟩
  case boolScrutinee =>
    obtain ⟨le,t⟩ := ih ok.1.1
    exact ⟨le,⟨t,issued.mono ok.1.2 le⟩,issued.mono ok.2 le⟩
  case eqRight =>
    obtain ⟨le,t⟩ := ih ok.2
    exact ⟨le,issued.mono ok.1 le,t⟩
  all_goals
    obtain ⟨le,t⟩ := ih ok.1
    exact ⟨le,t,issued.mono ok.2 le⟩

/-- Preserve the upper bound on region IDs at every evaluation position independently of typing. -/
theorem issued_step {i : WithST.dyn.Mode} {x y : WithST.dyn.Config i}
    (step : WithST.dyn.Step i x y) (ok : Issued i x) :
    supply i x ≤ supply i y ∧ Issued i y := by
  induction step with
  | root r =>
    rcases r with r | r
    · cases r with
      | embed r =>
        rcases r with r | r
        · cases r
          exact ⟨Nat.le_refl _,issued.subst (issued.lam.mp (issued.app.mp ok).1)
            (fun _ => (issued.app.mp ok).2)⟩
        · cases r
          exact ⟨Nat.le_refl _,issued.app.mpr ⟨(issued.app.mp ok).2,ok⟩⟩
    · exact root_issued r ok
  | @under i j x y f _ ih =>
    rcases f with f | f
    · cases f with
      | embed a =>
        rcases a with a | a
        · obtain ⟨n,e⟩ := x
          obtain ⟨k,t⟩ := y
          obtain ⟨le,h⟩ := ih (issued.app.mp ok).1
          exact ⟨le,issued.app.mpr ⟨h,issued.mono (issued.app.mp ok).2 le⟩⟩
        · cases a
    · exact frame_issued f ih ok

theorem issued_steps {i : WithST.dyn.Mode} {x y : WithST.dyn.Config i}
    (steps : WithST.dyn.Steps i x y) (ok : Issued i x) :
    supply i x ≤ supply i y ∧ Issued i y := by
  induction steps with
  | refl => exact ⟨Nat.le_refl _,ok⟩
  | cons step _ ih =>
    obtain ⟨le,h⟩ := issued_step step ok
    obtain ⟨le',h'⟩ := ih h
    exact ⟨Nat.le_trans le le',h'⟩

end Languages.SystemF.WithST
