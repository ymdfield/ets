import Languages.SystemF.Safety.Restore

/-! Recover a finite instrumented error derivation from stuckness after erasure. Distinguish stuck
subdemands from successful subdemands followed by a failed check. -/
namespace Languages.SystemF.WithST.Demand
open ETS ETS.Binding Languages.SystemF.ST ST.Runtime Instrumented
open ST.Erased (Expr)

variable {L : Scope} {n s : Nat}

theorem observe_tapp (e : Term L n) T : observe (tapp e T) = observe e := rfl
theorem observe_var (i : Fin L.cells) :
    observe (L := L) (n := n) (var i) = Erased.loc (L.name (L.address i).1) (L.address i).2 := rfl
theorem observe_seq (e x : Term L n) :
    observe (Runtime.seq e x) = Erased.seq (observe e) (observe x) := by
  unfold observe
  change Untyped.subst _ (Erased.seq (Erased.erase e) (Erased.erase x)) = _
  simp only [Untyped.subst,Erased.seq,TwoLevel.subst]
  erw [Signature.Action.run_node]
  congr 1
  funext p
  cases p <;> erw [TwoLevel.lift_term_zero] <;> rfl

private theorem head_value {v : Term L n} {i j} (h : Head v i j) :
    value (observe v) = true ∧
    (∀ x : Expr, 1 ≤ j → value (Untyped.app (observe v) x) = true) ∧
    (∀ x y : Expr, 2 ≤ j → value (Untyped.app (Untyped.app (observe v) x) y) = true) ∧
    j ≤ 2 := by
  induction h with
  | typeArg _ _ ih => exact ih
  | arg x _ ih =>
    rw [observe_app]
    exact ⟨ih.2.1 _ (by omega),fun y _ => ih.2.2.1 _ y (by omega),
      fun _ _ _ => by omega,by omega⟩
  | prim p =>
    cases p <;> refine ⟨rfl,?_,?_,?_⟩ <;> intros <;> first | rfl | decide | exact Nat.zero_le _ | contradiction
  | _ => refine ⟨rfl,?_,?_,?_⟩ <;> intros <;> first | rfl | decide | contradiction

theorem observed_value {v : Term L n} (h : Value v) : value (observe v) = true := by
  cases h with
  | head h => exact (head_value h).1
  | _ => rfl

theorem Halt.inside {i j : Erased.Mode} (f : Frame i j) {x : Erased.Config i}
    (stop : Halt j (wrap f x)) : Halt i x := by
  rintro ⟨y,t⟩
  exact stop ⟨_,.under f t⟩

private theorem stopped {e : Term L n} (bd : boundary e)
    (h : Halt .eval (s,observe e)) (v : value (observe e) = true) : Restored e := by
  obtain ⟨_,t⟩ := ofHalt h
  exact restore_value t bd v

private def Below (L : Scope) (n s bound : Nat) :=
  ∀ (e : Term L n), boundary e → size (observe e) < bound →
    Halt .eval (s,observe e) → value (observe e) = false → Fault L (.eval e) []

private theorem Below.result {b} (ih : Below L n s b) (e : Term L n) (bd : boundary e)
    (lt : size (observe e) < b) (h : Halt .eval (s,observe e)) : Restored e := by
  cases v : value (observe e) with
  | true => exact stopped bd h v
  | false => exact .inl (ih e bd lt h v)

private theorem inspect {q : Request L n} {e P} (test : Inspect q e P)
    (h : Restored e) :
    Fault L q [] ∨ ∃ v, Eval L e [] v ∧ observe v = observe e ∧ P v := by
  rcases h with err | ⟨k,le,v,ev,eq,_⟩
  · exact .inl (.inspect test err)
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · by_cases hv : P v
    · exact .inr ⟨v,ev,eq,hv⟩
    · exact .inl (.mismatch test ev hv)
  · exact .inl (.openValue test lt ev)

private theorem noRoot {i : Erased.Mode} {x y : Erased.Config i}
    (h : Halt i x) (r : Erased.Root Final i x y) : False :=
  h ⟨_,.root (.inr r)⟩

private theorem stuck_call {f arg : Term L n} (call : Callable f arg)
    (bd : boundary (app f arg)) (stop : Halt .eval (s,observe (app f arg)))
    (bad : value (observe (app f arg)) = false)
    (ih : Below L n s (size (observe (app f arg)))) : Fault L (.eval (app f arg)) [] := by
  cases call with
  | partialApp v => exact Bool.noConfusion (bad.symm.trans (observed_value v))
  | lam A b =>
    obtain ⟨body,eq⟩ : ∃ body, observe (L := L) (n := n) (lam A b) = Untyped.lam body :=
      source_form (observe (L := L) (n := n) (lam A b))
    rw [observe_app,eq] at stop
    exact False.elim (stop ⟨_,.root (.inl (.embed (i := ()) (.inl (.beta s body (observe arg)))))⟩)
  | fix T =>
    have eq : observe (L := L) (n := n) Fix.fix = Fix.erased :=
      source_form (observe (L := L) (n := n) Fix.fix)
    rw [observe_app,observe_tapp,eq] at stop
    exact False.elim (stop ⟨_,.root (.inl (.embed (i := ()) (.inr (.unfoldFix s (observe arg)))))⟩)
  | run T x =>
    rw [observe_app,observe_tapp,observe_op] at stop
    exact False.elim (noRoot stop (.enter _ _))
  | modify _ _ _ _ | modify' _ _ _ _ =>
    simp only [op2,observe_app,observe_tapp,observe_op] at stop
    first | exact False.elim (noRoot stop (.modify _ _ _))
          | exact False.elim (noRoot stop (.modify' _ _ _))
  | unitCase T e =>
    simp only [observe_app,observe_tapp,observe_op,size_app] at ih stop
    have sub := ih.result e ((bd.2 true).2 false) (by omega)
      (Halt.inside (.inr (.unitScrutinee (observe arg))) stop)
    rcases inspect (.unitCase T e arg) sub with err | ⟨_,_,eq,rfl⟩
    · exact err
    rw [← eq,unitVal,observe_op] at stop
    exact False.elim (noRoot stop (.unitCase _ _))
  | boolCase T e x =>
    simp only [observe_app,observe_tapp,observe_op,size_app] at ih stop
    have sub := ih.result e (((bd.2 true).2 true).2 false) (by omega)
      (Halt.inside (.inr (.boolScrutinee (observe x) (observe arg))) stop)
    rcases inspect (.boolCase T e x arg) sub with err | ⟨_,_,eq,b,rfl⟩
    · exact err
    rw [← eq,boolVal,observe_op] at stop
    exact False.elim (noRoot stop (.boolCase _ _ _ _))
  | read u T =>
    simp only [op2,observe_app,observe_tapp,observe_op,size_app] at ih stop
    have sub := ih.result arg (bd.2 false) (by omega) (Halt.inside (.inr .matchRead) stop)
    rcases inspect (.read u T arg) sub with err | ⟨_,_,eq,i,rfl⟩
    · exact err
    rw [← eq,observe_var] at stop
    exact False.elim (noRoot stop (.read _ _ _))
  | write u T e =>
    simp only [op2,observe_app,observe_tapp,observe_op,size_app] at ih stop
    have sub := ih.result e ((bd.2 true).2 false) (by omega)
      (Halt.inside (.inr (.matchWrite (observe arg))) stop)
    rcases inspect (.write u T e arg) sub with err | ⟨_,_,eq,i,rfl⟩
    · exact err
    rw [← eq,observe_var] at stop
    exact False.elim (noRoot stop (.write _ _ _ _))
  | compare u T e =>
    simp only [op2,observe_app,observe_tapp,observe_op,size_app] at ih stop
    have sub := ih.result e ((bd.2 true).2 false) (by omega)
      (Halt.inside (.inr (.eqLeft (observe arg))) stop)
    rcases inspect (.compare u T e arg) sub with err | ⟨_,ev,eq,i,rfl⟩
    · exact err
    rw [← eq,observe_var] at stop
    rcases ih.result arg (bd.2 false) (by omega)
        (Halt.inside (.inr (.eqRight (L.name (L.address i).1) (L.address i).2)) stop)
        with err | ⟨k,_,v,ex,same,_⟩
    · exact .left u T i ev err
    by_cases hv : ∃ j, v = var j
    · obtain ⟨j,rfl⟩ := hv
      rw [← same,observe_var] at stop
      exact False.elim (noRoot stop (.compare _ _ _ _ _))
    · exact .right u T i ev ex (.inr hv)

private theorem stuck_app {f x : Term L n} (bd : boundary (app f x))
    (stop : Halt .eval (s,observe (app f x))) (bad : value (observe (app f x)) = false)
    (ih : Below L n s (size (observe (app f x)))) : Fault L (.eval (app f x)) [] := by
  by_cases vf : Value f
  · by_cases call : Callable f x
    · exact stuck_call call bd stop bad ih
    · exact .apply x (.value vf) call
  have sub : Restored f := by
    rw [observe_app,size_app] at ih
    rw [observe_app] at stop
    exact ih.result f (bd.2 true) (by omega) (Halt.inside (functionFrame (observe x)) stop)
  rcases sub with err | ⟨k,le,g,ev,eq,bg⟩
  · exact .underApp x err
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · by_cases call : Callable g x
    · have same : observe (app f x) = observe (app g x) := by rw [observe_app,observe_app,eq]
      rw [same] at stop bad ih
      refine .function x vf ev (ys := []) (stuck_call call ?_ stop bad ih)
      refine ⟨trivial,?_⟩
      intro p; cases p
      · exact bd.2 false
      · exact bg
    · exact .apply x ev call
  · exact .openApp x lt ev

/-- Ordinary evaluation that can neither step nor finish after erasure. Only descent into type
syntax leaves erased size unchanged; then the number of leading type constructs decreases by
one. -/
theorem stuck_eval {e : Term L n} (bd : boundary e)
    (stop : Halt .eval (s,observe e)) (bad : value (observe e) = false) :
    Fault L (.eval e) [] := by
  generalize hw : size (observe e) = w
  induction w using Nat.strongRecOn generalizing n with
  | ind w outer =>
    have smaller : ∀ n, Below L n s w :=
      fun _ _ bd lt halt no => outer _ lt bd halt no rfl
    generalize hd : depth e = d
    induction d using Nat.strongRecOn generalizing n with
    | ind d inner =>
      cases e with
      | node a c =>
        rcases a with u | (a | ((a | a) | a))
        · exact Bool.noConfusion (show true = false from bad)
        · cases a with
          | lam => exact Bool.noConfusion (show true = false from bad)
          | tabs =>
            have eq : (Tree.node _ c : Term L n) = tabs (c ()) := by
              apply congrArg (Tree.node _); funext j; cases j; rfl
            rw [eq] at hd ⊢
            exact .tabs (inner _ (hd ▸ (Peel.tabs (L := L) (n := n) (c ())).decreases)
              (bd.2 ()) stop bad hw rfl)
          | tapp =>
            have eq : (Tree.node _ c : Term L n) = tapp (c true) (c false) := by
              apply congrArg (Tree.node _); funext j; cases j <;> rfl
            rw [eq] at hd ⊢
            exact .underType _ (inner _ (hd ▸ (Peel.tapp (L := L) (n := n) (c true) (c false)).decreases)
              (bd.2 true) stop bad hw rfl)
          | app =>
            have eq : (Tree.node _ c : Term L n) = app (c true) (c false) := by
              apply congrArg (Tree.node _); funext j; cases j <;> rfl
            rw [eq] at bd stop bad hw ⊢
            exact stuck_app bd stop bad (hw.symm ▸ smaller n)
        · cases a; exact Bool.noConfusion (show true = false from bad)
        · cases a; exact Bool.noConfusion (show true = false from bad)
        · cases a with
          | run | hide => exact False.elim bd.1
          | getST | setST => exact Bool.noConfusion (show true = false from bad)
          | seq =>
            have eq : (Tree.node _ c : Term L n) = Runtime.seq (c true) (c false) := by
              apply congrArg (Tree.node _); funext j; cases j <;> rfl
            rw [eq] at stop hw ⊢
            erw [observe_seq] at stop hw
            erw [size_seq] at hw
            refine .force (smaller n (c true) (bd.2 true) (by omega)
              (Halt.inside (.inr (.seqFirst (observe (L := L) (n := n) (c false)))) stop) ?_)
            cases hv : value (observe (L := L) (n := n) (c true)) with
            | false => rfl
            | true => exact False.elim (noRoot stop (.force _ _ _ (value_final hv)))

theorem restore_halt {e : Term L n} (bd : boundary e) (stop : Halt .eval (s,observe e)) :
    Restored e := by
  cases v : value (observe e) with
  | true => exact stopped bd stop v
  | false => exact .inl (stuck_eval bd stop v)

def observeHeap (h : Heap L n) : Erased.Heap 0 := ⟨h.1,observe ∘ h.2⟩

private theorem ready_ret {r h e} (v : ready (.exec r) (s,h,e) = true) :
    ∃ x, e = Erased.ret x := by
  have eq := source_form e
  simp only [ready] at v
  cases he : form e <;> rw [he] at v eq <;> try contradiction
  case app f x =>
    dsimp only at v eq
    have ef := source_form f
    cases hf : form f <;> rw [hf] at v ef <;> try contradiction
    case prim p =>
      cases p <;> try contradiction
      subst f
      exact ⟨x,eq⟩

private theorem stuck_action {r : Fin L.regions} {h : Heap L n} {e : Term L n}
    (act : Action r e) (bd : boundary e)
    (stop : Halt (.exec (L.name r)) (s,observeHeap h,observe e))
    (bad : ready (.exec (L.name r)) (s,observeHeap h,observe e) = false)
    (ih : ∀ u : Term L n, boundary u → size (observe u) < size (observe e) →
      Halt (.exec (L.name r)) (s,observeHeap h,observe u) →
      ready (.exec (L.name r)) (s,observeHeap h,observe u) = false →
      Fault L (.exec r h u) []) : Fault L (.exec r h e) [] := by
  cases act with
  | pure => exact Bool.noConfusion (show true = false from bad)
  | newRef =>
    simp only [newSTRef,op2,observe_app,observe_tapp,observe_op] at stop
    exact False.elim (noRoot stop (.newRef _ _ _ _))
  | bind T U u f =>
    simp only [bindM,op2,observe_app,observe_tapp,observe_op,size_app] at stop ih
    refine .bind T U (ih u ((bd.2 true).2 false) (by omega)
      (Halt.inside (.inr (.underBind (L.name r) (observe f))) stop) ?_)
    cases hv : ready (.exec (L.name r)) (s,observeHeap h,observe u) with
    | false => rfl
    | true =>
      obtain ⟨x,eq⟩ := ready_ret hv
      rw [eq] at stop
      exact False.elim (noRoot stop (.bindPure _ _ _ _ _))
  | get T u =>
    have eq : observe (L := L) (n := n) getST = Erased.getST :=
      source_form (observe (L := L) (n := n) getST)
    rw [observe_app,observe_tapp,observe_tapp,eq] at stop
    have sub := restore_halt (e := u) (s := s) (bd.2 false)
      (Halt.inside (.inr (.forceGet (L.name r) (observeHeap h))) stop)
    rcases inspect (.get r h T u) sub with err | ⟨_,_,same,i,rfl,j,addr⟩
    · exact err
    rw [← same,observe_var,addr] at stop
    exact False.elim (noRoot stop (.get s (L.name r) (observeHeap h) j (L.name r)))
  | set T u x =>
    have eq : observe (L := L) (n := n) setST = Erased.setST :=
      source_form (observe (L := L) (n := n) setST)
    rw [observe_app,observe_app,observe_tapp,observe_tapp,eq] at stop
    have sub := restore_halt (e := u) (s := s) ((bd.2 true).2 false)
      (Halt.inside (.inr (.forceSet (L.name r) (observeHeap h) (observe x))) stop)
    rcases inspect (.set r h T u x) sub with err | ⟨_,_,same,i,rfl,j,addr⟩
    · exact err
    rw [← same,observe_var,addr] at stop
    exact False.elim (noRoot stop (.set s (L.name r) (observeHeap h) j (L.name r) (observe x)))

/-- `bind` propagates stuckness of the preceding computation. A location meeting the read or write
success condition would also permit an erased step at the same address, contradicting
stuckness. -/
theorem stuck_exec {r : Fin L.regions} {h : Heap L n} {e : Term L n} (bd : boundary e)
    (stop : Halt (.exec (L.name r)) (s,observeHeap h,observe e))
    (bad : ready (.exec (L.name r)) (s,observeHeap h,observe e) = false) :
    Fault L (.exec r h e) [] := by
  generalize hw : size (observe e) = w
  induction w using Nat.strongRecOn generalizing e with
  | ind w outer =>
    have ih : ∀ u : Term L n, boundary u → size (observe u) < size (observe e) →
        Halt (.exec (L.name r)) (s,observeHeap h,observe u) →
        ready (.exec (L.name r)) (s,observeHeap h,observe u) = false →
        Fault L (.exec r h u) [] :=
      fun _ bd lt halt no => outer _ (hw ▸ lt) bd halt no rfl
    by_cases ve : Value e
    · by_cases act : Action r e
      · exact stuck_action act bd stop bad ih
      · exact .action _ _ (.value ve) act
    have sub := restore_halt (e := e) (s := s) bd
      (Halt.inside (.inr (.ordinary (L.name r) (observeHeap h))) stop)
    rcases sub with err | ⟨k,le,u,ev,eq,bu⟩
    · exact .ordinary _ _ err
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · by_cases act : Action r u
      · rw [← eq] at ih stop bad
        exact .execute _ _ ve ev (ys := []) (stuck_action act bu stop bad ih)
      · exact .action _ _ ev act
    · exact .openAction _ _ lt ev

theorem restore_execution {r : Fin L.regions} {h : Heap L n} {e : Term L n} (bd : boundary e)
    (stop : Halt (.exec (L.name r)) (s,observeHeap h,observe e)) :
    Fault L (.exec r h e) [] ∨
      ∃ x, Exec L r h e [] h x ∧ Erased.ret (observe x) = observe e := by
  cases v : ready (.exec (L.name r)) (s,observeHeap h,observe e) with
  | true =>
    obtain ⟨_,t⟩ := ofHalt stop
    exact restore_pure r h t bd v
  | false => exact .inl (stuck_exec bd stop v)

end Languages.SystemF.WithST.Demand
