import Languages.SystemFC.LocalState.Projection.Cost
import Languages.SystemFC.LocalState.Regions.Focus

/-! Extract erased values from typed final judgments. Type variable counts are unrestricted. The
initial judgment requires only evaluation positions without term variables, including under
type abstractions. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding

private def asClosed (e : Tm ops n u m) (h : m = 0) : Expr :=
  Eq.rec (motive := fun k _ => Term k) (erase e) h

private def FinalImage : Sigma (ST.Config ops) → Prop
  | ⟨.inl .top,e⟩ => Value (erase e)
  | ⟨.inl (.eval _ _ m _),e⟩ | ⟨.inl (.val _ _ m _),e⟩ =>
    ∀ h : m = 0, Value (asClosed e h)
  | ⟨.inr (.exec _ _ m _ _),(_,e)⟩ => ∀ h : m = 0, ∃ y, asClosed e h = ret y

private theorem finalImage : IC.Cases finals finals FinalImage := by
  rintro j (⟨i,⟨(⟨a,p⟩ | e),rfl⟩⟩ | ⟨a,p⟩ | e) ps ih
  · cases a <;> obtain ⟨rfl⟩ := p
    case finished => exact ih (0 : Fin 1) rfl
    all_goals rintro rfl
    case vLam => unfold asClosed; erw [erase_lam]; exact .lam
    case vCo => unfold asClosed; erw [erase_cabs]; exact .delay
    case vCon => unfold asClosed; erw [erase_con]; exact Value.con ..
    case vAll => unfold asClosed; erw [erase_tabs]; exact ih (0 : Fin 1) rfl
    case done => exact ih (0 : Fin 1) rfl
    case castDone => unfold asClosed; erw [erase_cast]; exact ih (0 : Fin 1) rfl
  · cases e
  · cases a <;> obtain ⟨rfl⟩ := p <;> rintro rfl
    all_goals
      simp only [asClosed,ST.op2,ST.ret,ST.bindM,ST.newSTRef,erase_app,erase_tapp,
        erase_op,erase_loc,erase_get,erase_set]
    case execDone => exact ⟨_,rfl⟩
    case partialRef =>
      rename_i cond _ _
      rcases cond with rfl | rfl | rfl | rfl
      · exact .partialWrite
      · exact .partialModify
      · exact .partialStrict
      · exact .partialEq
    all_goals first | exact .prim | exact .partialBind | exact .pure | exact .bind
                    | exact .new | exact .get | exact .set | exact .loc
  · cases e

theorem final_value {g : WithPrelude source} {w : ST.World ops} {x : Tm ops 0 0 0}
    (h : (WithST g).dyn.Final (WithST g).start (w,x)) : Value (erase x) := by
  obtain ⟨⟨p⟩,_⟩ := h
  exact finalImage.derive (j := ⟨.inl .top,x⟩) p

theorem eval_value {Γ : Env ops n u 0} {x : Tm ops n u 0}
    (h : Derives finals ⟨ST.eval n u 0 Γ,x⟩) : Value (erase x) :=
  finalImage.derive h rfl

def heap (h : ST.Heap ops n u 0) : Heap := ⟨h.1,fun j => erase (h.2.2 j)⟩

theorem heap_allocate (h : ST.Heap ops n u 0) (A x) :
    heap (ST.allocate h A x) = allocate (heap h) (erase x) := by
  apply congrArg (Sigma.mk (h.1+1))
  funext i
  cases i using Fin.lastCases <;>
    simp only [ST.allocate,heap,snoc_castSucc,snoc_last]

theorem heap_update (h : ST.Heap ops n u 0) (i : Fin h.1) (x) :
    heap (ST.update h i x) = update (heap h) i (erase x) := by
  apply congrArg (Sigma.mk h.1)
  funext j
  change Fin h.1 at j
  simp only [ST.update,heap]; split <;> simp_all

theorem erase_match {x : Tm ops n u m} {ρ j A}
    (h : ST.Matches (ST.Runtime.loc ρ j A) x) : erase x = .loc (number ρ) j := by
  cases h <;> simp only [erase_cast,erase_loc]

theorem erase_close (r) (z : ST.State ops n u 0) :
    erase (ST.closeRun r z) = .run r (heap z.1).2 (erase z.2) := erase_run ..

theorem erase_join (xs : Fin d → Tm ops n u 0) :
    (fun i => erase (joinVec (var (m := 0)) xs i)) = joinVec Term.var (fun i => erase (xs i)) := by
  funext i
  cases i using Fin.addCases with
  | left i => exact Fin.elim0 i
  | right => simp only [joinVec,Fin.addCases_right]

theorem erase_single (x : Tm ops n u 0) :
    (fun i => erase (snoc (var (m := 0)) x i)) = (fun _ => erase x) := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [snoc_last]
  | cast j => exact Fin.elim0 j

theorem erase_modify (s A) (x y : Tm ops n u 0) :
    erase (ST.updateBody (fun _ b => b) s A x y) =
      modifyBody (fun _ b => b) (erase x) (erase y) ∧
    erase (ST.updateBody ST.Runtime.seq s A x y) =
      modifyBody Term.seq (erase x) (erase y) := by
  have lift (a : Tm ops n u 0) :
      erase (subst tvar cvar (fun i : Fin 0 => var i.castSucc) a) =
        (erase a).rename (Fin.elim0 : Fin 0 → Fin 1) := by
    rw [erase_subst,← Term.lift_eq]
    exact Term.subst_lift (m := 0) (erase a) _
  constructor <;> simp only [ST.updateBody,ST.bindM,ST.writeSTRef,ST.readSTRef,ST.op2,
    erase_app,erase_tapp,erase_lam,erase_seq,erase_op,lift,erase_var] <;> rfl

/-- Administrative steps preserve erasure and strictly decrease cost. Ordinary steps have no cost
bound. -/
def Image (i : Mode) (x y : Config i) (a b : Cost) :=
  (x = y ∧ Cost.Drops a b) ∨ dyn.Step i x y

theorem Image.wrap {i j a b c d} (f : Frame i j) {x y : Config i} (h : Image i x y a b)
    (lt : Cost.Drops a b → Cost.Drops c d) :
    Image j (fill f x) (fill f y) c d := by
  rcases h with ⟨rfl,e⟩ | s
  · exact .inl ⟨rfl,lt e⟩
  · exact .inr (.under f s)

theorem Image.map {i a b c d} {x y : Config i} (h : Image i x y a b)
    (lt : Cost.Drops a b → Cost.Drops c d) : Image i x y c d :=
  h.imp_left (fun e => ⟨e.1,lt e.2⟩)

theorem fc_root {p : Parameter ops} {H F} {Γ : Env ops n u 0}
    {x y : Tm ops n u 0} (a : SystemFC.Root p H F (.eval n u 0 Γ) x y) (l : Nat) :
    Image .eval (l,erase x) (l,erase y) (cost x) (cost y) := by
  cases a <;> simp only [erase_app,erase_tapp,erase_capp,erase_lam,erase_tabs,erase_cabs,
    erase_subst,erase_cast,erase_cases,erase_con,erase_join,erase_single,erase_var,Term.subst_id]
  case sBeta => exact .inr (.root Root.beta)
  case sCBeta => exact .inr (.root Root.cBeta)
  case sIota => exact .inr (.root (Root.iota ..))
  case sKPush =>
    rename_i xs ys _ cond
    have eq : (fun i => erase (ys i)) = (fun i => erase (xs i)) := by
      funext i
      obtain ⟨_,_,e⟩ := cond.2.2.2 i
      rw [e,erase_cast]
    rw [eq,cost_cases,cost_cases,cost_cast]
    refine .inl ⟨rfl,cost_fields _ _ _ _ _ xs ys ?_⟩
    intro i
    obtain ⟨γ,_,e⟩ := cond.2.2.2 i
    exact ⟨γ,e⟩
  all_goals
    simp only [cost_app,cost_cast,cost_tabs,cost_tapp,cost_capp]
    refine .inl ⟨rfl,?_⟩
  case sTBeta => exact cost_beta ..
  case sTrans => exact Cost.merge _
  case sPush => exact Cost.push ..
  all_goals exact Cost.pushUnary _

open ST.Runtime
variable {Γ : Env ops n u 0} {w : ST.World ops}

theorem issued_eq {r t} (a : ST.World.issued w r) (b : ST.World.issued w t) :
    number r = number t ↔ r = t := by
  refine ⟨?_,congrArg _⟩
  cases r <;> cases t <;> intro e <;> cases e <;> try rfl
  · obtain ⟨_,_,_,_,p⟩ := b
    cases a.symm.trans p
  · obtain ⟨_,_,_,_,p⟩ := a
    cases b.symm.trans p

theorem st_eval {H} {x y : Tm ops n u 0}
    (a : ST.Root H (fun i t => Derives finals ⟨i,t⟩) (ST.eval n u 0 Γ) x y)
    (ok : present w x) :
    Image .eval (w.length,erase x) (w.length,erase y) (cost x) (cost y) := by
  cases a
  case compare =>
    rename_i r t i j s A B C x y p q
    obtain ⟨u,v⟩ := present_compare ok
    have e : (number r = number t ∧ i = j) ↔ (r = t ∧ i = j) :=
      and_congr (issued_eq (present_match p u).1 (present_match q v).1) Iff.rfl
    simp only [ST.eqSTRef,ST.op2,erase_app,erase_tapp,erase_op,erase_match p,erase_match q]
    have bEq : decide (number r = number t ∧ i = j) = decide (r = t ∧ i = j) :=
      decide_eq_decide.mpr e
    rw [← bEq]
    exact .inr (.root Root.compare)
  case read =>
    rename_i h
    obtain ⟨_,_,_,p⟩ := h
    simp only [ST.readSTRef,ST.op2,erase_app,erase_tapp,erase_op,erase_get,erase_match p]
    exact .inr (.root Root.read)
  case write =>
    rename_i h
    obtain ⟨_,_,_,p⟩ := h
    simp only [ST.writeSTRef,ST.bindM,ST.ret,ST.op2,erase_app,erase_tapp,erase_lam,erase_op,
      erase_set,erase_match p]
    exact .inr (.root Root.writeRef)
  case exit =>
    simp only [erase_close,ST.ret,ST.op2,erase_app,erase_tapp,erase_op,erase_retire]
    exact .inr (.root Root.exit)
  case modify =>
    rename_i s A x f
    simp only [ST.modifySTRef,ST.op2,erase_app,erase_tapp,erase_op,(erase_modify s A x f).1]
    exact .inr (.root Root.modify)
  case modify' =>
    rename_i s A x f
    simp only [ST.modifySTRef',ST.op2,erase_app,erase_tapp,erase_op,(erase_modify s A x f).2]
    exact .inr (.root Root.modify')
  case force =>
    rename_i p
    rw [erase_seq]
    exact .inr (.root (Root.force (eval_value p)))

theorem st_exec {H F} {x y : ST.State ops n u 0}
    (a : ST.Root H F (ST.exec n u 0 Γ r) x y) (l : Nat) :
    Image (.exec r) (l,heap x.1,erase x.2) (l,heap y.1,erase y.2) (cost x.2) (cost y.2) := by
  cases a <;> simp only [ST.bindM,ST.ret,ST.newSTRef,ST.op2,erase_app,erase_tapp,erase_op,
    erase_cast,erase_loc,erase_get,erase_set,heap_allocate,heap_update]
  case bindPure => exact .inr (.root Root.bindPure)
  case newRef => exact .inr (.root Root.newRef)
  case castPure =>
    simp only [cost_app,cost_tapp,cost_cast,cost_op]
    exact .inl ⟨rfl,Cost.pure ..⟩
  case get | castGet => exact .inr (.root (Root.get _ _))
  case set | castSet => exact .inr (.root (Root.set _ _))

theorem enter {H} {x y : ST.World ops × Tm ops n u 0}
    (a : ST.Allocation H (ST.eval n u 0 Γ) x y) :
    Image .eval (x.1.length,erase x.2) (y.1.length,erase y.2) (cost x.2) (cost y.2) := by
  cases a
  simp only [ST.runST,erase_app,erase_tapp,erase_op,erase_close,List.length_append,
    List.length_cons,List.length_nil]
  have e : heap (ST.nilHeap (E := ops) (n := n) (u := u) (m := 0)) = empty :=
    congrArg (Sigma.mk 0) (funext fun i => nomatch i)
  rw [e]
  exact .inr (.root Root.enter)

theorem allocate_equal {H} {x y : ST.World ops × ST.State ops n u 0}
    (a : ST.Allocation H (ST.exec n u 0 Γ r) x y) :
    Image (.exec r) (x.1.length,heap x.2.1,erase x.2.2) (y.1.length,heap y.2.1,erase y.2.2)
      (cost x.2.2) (cost y.2.2) := by
  cases a
  simp only [ST.ret,ST.newSTRef,ST.op2,erase_app,erase_tapp,erase_op,erase_cast,erase_loc,
    heap_allocate]
  exact .inr (.root Root.newRef)

end Languages.SystemFC.WithST.Erased
