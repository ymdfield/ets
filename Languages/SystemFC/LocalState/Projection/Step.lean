import Languages.SystemFC.LocalState.Projection.Roots

/-! Project the initial judgment of `WithST` onto erased ordinary evaluation. Since type
abstraction adds type variables, close only term variables in the induction. -/
namespace Languages.SystemFC.WithST.Erased
open ETS
variable {g : WithPrelude source} {i j : ST.Mode ops} {w v : ST.World ops}

private def Projects (w v : ST.World ops) : ∀ i, ST.Config ops i → ST.Config ops i → Prop
  | .inl .top,x,y => Image .eval (w.length,erase x) (v.length,erase y) (cost x) (cost y)
  | .inl (.eval _ _ 0 _),x,y => Image .eval (w.length,erase x) (v.length,erase y) (cost x) (cost y)
  | .inr (.exec _ _ 0 _ r),x,y =>
    Image (.exec r) (w.length,heap x.1,erase x.2) (v.length,heap y.1,erase y.2) (cost x.2) (cost y.2)
  | _,_,_ => True

private theorem length_after (w : ST.World ops) (i) (x : ST.Config ops i) :
    (ST.World.afterRoot w i x).length = w.length := by
  rcases i with (_|_|_) | ⟨_⟩ <;> try rfl
  rename_i n u m Γ
  change Tm ops n u m at x
  change (ST.World.afterEval w Γ x).length = _
  unfold ST.World.afterEval
  split
  · simp [ST.World.finish]
  · split <;> simp [ST.World.specialize]
  · simp [ST.World.seal]
  · rfl

private theorem root_image {x y : ST.Config ops i}
    (s : (WithST g).dyn.root i (w,x) (v,y)) (h : Present w i x) : Projects w v i x y := by
  rcases s with ⟨e,a⟩ | a
  · have same := (congrArg List.length e).trans (length_after w i x)
    rcases a with ⟨a|a⟩ | a | a
    · rename_i k _ _
      cases k with
      | top | val => cases a
      | eval n u m Γ =>
        cases m
        · unfold Projects
          rw [same]
          exact fc_root a _
        · trivial
    · cases a
    · rcases i with (_|⟨n,u,m,Γ⟩|_) | ⟨n,u,m,Γ,r⟩
      · cases a
      · cases m
        · unfold Projects
          rw [same]
          exact st_eval a h
        · trivial
      · cases a
      · cases m
        · unfold Projects
          rw [same]
          exact st_exec a _
        · trivial
    · cases a
  · rcases i with (_|⟨n,u,m,Γ⟩|_) | ⟨n,u,m,Γ,r⟩
    · cases a
    · cases m
      · exact enter a
      · trivial
    · cases a
    · cases m
      · exact allocate_equal a
      · trivial

private theorem eval_image {Γ : Env ops n u 0} (x y : Tm ops n u 0) :
    Projects w v (ST.eval n u 0 Γ) x y ↔
      Image .eval (w.length,erase x) (v.length,erase y) (cost x) (cost y) := Iff.rfl

private theorem exec_image {Γ : Env ops n u 0} (x y : ST.State ops n u 0) :
    Projects w v (ST.exec n u 0 Γ r) x y ↔
      Image (.exec r) (w.length,heap x.1,erase x.2) (v.length,heap y.1,erase y.2)
        (cost x.2) (cost y.2) := Iff.rfl

private theorem fc_frame {i j} (f : SystemFC.Frame ops i j)
    (x y : SystemFC.Config ops i) (s : Projects w v (.inl i) x y) :
    Projects w v (.inl j) (SystemFC.fill f x) (SystemFC.fill f y) := by
  rcases f with _ | ⟨_,_,m,_⟩ | ⟨_,_,m,_,a⟩ | ⟨_,_,m,_⟩ | ⟨_,_,m,_⟩ | ⟨_,_,m,_⟩ |
    ⟨_,ks,_,_,d,_,_,m,_,_,rhs⟩
  case observe => exact s
  all_goals cases m
  all_goals try trivial
  all_goals erw [eval_image]
  all_goals simp only [SystemFC.fill,erase_app,erase_tapp,erase_tabs,erase_capp,
    erase_cast,erase_cases,cost_app,cost_tapp,cost_tabs,cost_capp,cost_cast,cost_cases]
  case sAppCong.zero => exact Image.wrap (.app (erase a)) s (fun h => h.left _)
  case sCAppCong.zero => exact Image.wrap .force s Cost.Drops.unary
  case sCaseCong.zero => exact Image.wrap (.cases ks d (fun i => erase (rhs i))) s id
  case sCastCong.zero => exact Image.map s Cost.Drops.cast
  all_goals exact Image.map s Cost.Drops.unary

private theorem st_frame (f : ST.Frame ops (Holds g) i j)
    (x y : ST.Config ops i) (s : Projects w v i x y) :
    Projects w v j (ST.fill f x) (ST.fill f y) := by
  rcases f with ⟨n,u,m,r,_⟩ | ⟨n,u,m,r,_,t⟩ | ⟨n,u,m,r,_,_,_,_,k,_⟩ | ⟨n,u,m,r,_,_⟩ |
    @⟨n,u,m,_,_,_⟩ | @⟨n,u,m,_,_,_,z⟩ | @⟨n,u,m,_,r,t,_,_,_⟩ | @⟨n,u,m,_,r,t,_,_,z,_⟩ |
    @⟨n,u,m,_,_,_,z⟩ | @⟨n,u,m,_,_,_,_,h⟩ | @⟨n,u,m,_,z⟩
  all_goals cases m
  all_goals try trivial
  all_goals first | change Tm ops n u 0 at x y | change ST.State ops n u 0 at x y
  all_goals first | erw [eval_image] | erw [exec_image]
  all_goals simp only [ST.fill,ST.bindM,ST.readSTRef,ST.writeSTRef,ST.eqSTRef,ST.op2,
    erase_close,erase_app,erase_tapp,erase_op,erase_cast,erase_get,erase_set,erase_seq,
    cost_run,cost_app,cost_cast,cost_get,cost_set,cost_seq]
  case underRun.zero => exact Image.wrap (.underRun r) s id
  case ordinary.zero => exact Image.wrap (.ordinary (r := r) (heap t)) s id
  case underBind.zero => exact Image.wrap (.underBind (erase k)) s (fun h => (h.right _).left _)
  case underCast.zero => exact Image.map s Cost.Drops.cast
  case matchRead.zero => exact Image.wrap .matchRead s (fun h => h.right _)
  case matchWrite.zero => exact Image.wrap (.matchWrite (erase z)) s (fun h => (h.right _).left _)
  case forceGet.zero => exact Image.wrap (.forceGet (r := r) (heap t)) s id
  case forceSet.zero => exact Image.wrap (.forceSet (r := r) (heap t) (erase z)) s id
  case eqLeft.zero => exact Image.wrap (.eqLeft (erase z)) s (fun h => (h.right _).left _)
  case eqRight.zero =>
    obtain ⟨r,i,_,p⟩ := h
    rw [erase_match p]
    exact Image.wrap (.eqRight (number r) i) s (fun h => h.right _)
  case seqFirst.zero => exact Image.wrap (.seqFirst (erase z)) s id

private theorem step_image {i : (WithST g).dyn.Mode} {a b : (WithST g).dyn.Config i}
    (s : (WithST g).dyn.Step i a b) (h : Present a.1 i a.2) : Projects a.1 b.1 i a.2 b.2 := by
  induction s with
  | root r => exact root_image r h
  | under f _ ih =>
    have p := ih (present_frame f h).1
    rcases f with ⟨f|e⟩ | f | e
    · exact fc_frame f _ _ p
    · cases e
    · exact st_frame f _ _ p
    · cases e

abbrev Machine := ST.World ops × Tm ops 0 0 0
def view (x : Machine) : Config .eval := (x.1.length,erase x.2)

theorem project_step {a b : Machine} {A}
    (h : OK (WithST g) (WithST g).start a A)
    (s : (WithST g).dyn.Step (WithST g).start a b) :
    Image .eval (view a) (view b) (cost a.2) (cost b.2) :=
  step_image s (present_stack (ok_iff.mp h).1).1

end Languages.SystemFC.WithST.Erased
