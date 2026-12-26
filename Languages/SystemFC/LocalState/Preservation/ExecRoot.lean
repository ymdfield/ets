import Languages.SystemFC.LocalState.Stack.Endpoints

/-! Where an execution rule applies, the heap and action, including unevaluated continuations, are
`unstacked`. Allocation extends only the tail of the cell sequence. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n r u m : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {h : Heap ops n 0 0} {s A : Ty ops n} {x : Tm ops n 0 0}

theorem plainOp2 {p} : plain w n (op2 (u := u) (m := m) p s A) ↔ plain w n s ∧ plain w n A := by
  have q : plain w n (ST.op (E := ops) (n := n) (u := u) (m := m) p) := fun i => nomatch i
  simp [op2,plainTapp,q]

theorem plainRet {x : Tm ops n u m} (a : plain w n s) (b : plain w n A) (p : plain w n x) :
    plain w n (ret s A x) := plainApp.mpr ⟨plainOp2.mpr ⟨a,b⟩,p⟩

private theorem Waiting.update (u : Waiting w r h) (i : Fin h.1) (p : plain w n x) :
    Waiting w r (ST.update h i x) := by
  refine ⟨u.1,fun j => ⟨(u.2 j).1,?_⟩⟩
  simp only [ST.update]
  split
  · exact p
  · exact (u.2 j).2

private theorem Waiting.allocate (u : Waiting w r h) (a : plain w n A) (p : plain w n x) :
    Waiting w r (ST.allocate h A x) := by
  refine ⟨u.1,?_⟩
  simp only [ST.allocate]
  intro j
  cases j using Fin.lastCases with
  | last => simp only [snoc_last]; exact ⟨a,p⟩
  | cast i => simp only [snoc_castSucc]; exact u.2 i

theorem execRootStack {F} {z z' : State ops n 0 0}
    (step : ST.Root (Holds g) F (exec n 0 0 Γ r) z z') (stack : ExecStack g w Γ r z) :
    unstacked w (exec n 0 0 Γ r) z ∧ ExecStack g w Γ r z' := by
  cases step
  case bindPure =>
    obtain ⟨u,k,f⟩ := execBind stack
    obtain ⟨a,b,c⟩ := execPartial (by intro e; cases e) u
    exact ⟨⟨b.1,b.2,plainApp.mpr ⟨plainApp.mpr ⟨k,c⟩,f⟩⟩,
      .focus ⟨b.1,b.2,plainApp.mpr ⟨f,(plainApp.mp c).2⟩⟩ a⟩
  case newRef =>
    obtain ⟨a,b,c⟩ := execPartial (by intro e; cases e) stack
    obtain ⟨k,x⟩ := plainApp.mp c
    obtain ⟨t,s⟩ := plainOp2.mp k
    have u := b.allocate t x
    exact ⟨⟨b.1,b.2,c⟩,.focus ⟨u.1,u.2,plainRet s (plainBin.mpr ⟨s,t⟩)
      ⟨b.1,plain_scope.mpr t⟩⟩ (a.cells fun i => (u.2 i).1)⟩
  case castPure =>
    rename_i co
    obtain ⟨u,q⟩ := execCast stack
    obtain ⟨a,b,c⟩ := execPartial (by intro e; cases e) u
    obtain ⟨k,t⟩ := plainBin.mp (plainEndpoints co q).2
    exact ⟨⟨b.1,b.2,plainCast.mpr ⟨c,q⟩⟩,.focus ⟨b.1,b.2,
      plainRet k t (plainCast.mpr ⟨(plainApp.mp c).2,fun _ => plain_scope.mpr q⟩)⟩ a⟩
  case get =>
    rename_i i
    obtain ⟨b,u,k,t⟩ := execGet stack
    obtain ⟨a,c⟩ := evalLoc u
    exact ⟨⟨b.1,b.2,plainGet.mpr ⟨k,t,c⟩⟩,.focus ⟨b.1,b.2,plainRet k t (b.2 i).2⟩ a⟩
  case castGet =>
    rename_i i _
    obtain ⟨b,u,k,t⟩ := execGet stack
    obtain ⟨a,c⟩ := evalMatch (.cast _) u
    exact ⟨⟨b.1,b.2,plainGet.mpr ⟨k,t,c⟩⟩,.focus ⟨b.1,b.2,plainRet k t (plainCast.mpr
      ⟨(b.2 i).2,fun _ => plain_scope.mpr (plainCast.mp c).2⟩)⟩ a⟩
  case set =>
    rename_i i _
    obtain ⟨b,u,k,t,y⟩ := execSet stack
    obtain ⟨a,c⟩ := evalLoc u
    exact ⟨⟨b.1,b.2,plainSet.mpr ⟨k,t,c,y⟩⟩,.focus
      ⟨b.1,(b.update i y).2,plainRet k (plainBin.mpr ⟨k,t⟩) c⟩ a⟩
  case castSet =>
    rename_i i _ _
    obtain ⟨b,u,k,t,y⟩ := execSet stack
    obtain ⟨a,c⟩ := evalMatch (.cast _) u
    refine ⟨⟨b.1,b.2,plainSet.mpr ⟨k,t,c,y⟩⟩,.focus
      ⟨b.1,(b.update i (plainCast.mpr ⟨y,?_⟩)).2,plainRet k (plainBin.mpr ⟨k,t⟩) c⟩ a⟩
    intro j; cases j; apply plain_scope.mpr
    exact fun _ => plain_scope.mpr (plainCast.mp c).2

theorem execAllocationStack {z z' : State ops n 0 0} {v}
    (step : ST.Allocation (Holds g) (exec n 0 0 Γ r) (w,z) (v,z'))
    (stack : ExecStack g w Γ r z) :
    unstacked w (exec n 0 0 Γ r) z ∧ ExecStack g v Γ r z' ∧ v = w := by
  cases step
  obtain ⟨a,b,c⟩ := execPartial (by intro e; cases e) stack
  obtain ⟨k,x⟩ := plainApp.mp c
  obtain ⟨t,s⟩ := plainOp2.mp k
  have u := b.allocate t x
  refine ⟨⟨b.1,b.2,c⟩,.focus ⟨u.1,u.2,plainRet s (plainBin.mpr ⟨s,t⟩)
    (plainCast.mpr ⟨⟨b.1,?_⟩,?_⟩)⟩ (a.cells fun i => (u.2 i).1),rfl⟩
  · exact plain_scope.mpr t
  rintro (⟨⟩|i)
  · apply plain_scope.mpr; intro j; cases j
  apply plain_scope.mpr
  cases i using Fin.lastCases with
  | cast i => rw [snoc_castSucc]; assumption
  | last =>
    rw [snoc_last]
    intro j; cases j; apply plain_scope.mpr
    exact fun _ => plain_scope.mpr t

end Languages.SystemFC.WithST
