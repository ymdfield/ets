import Languages.SystemF.Safety.Store

/-! Reconstruct evaluation of type abstractions, type applications and function positions from
erased final forms. Do not demand evaluation of non-strict arguments, including the argument
of `pure`. -/
namespace Languages.SystemF.WithST.Demand
open ETS ETS.Binding Languages.SystemF.ST ST.Runtime Instrumented
open ST.Erased (Expr erase)

variable {L : Scope} {n k : Nat}

def observe (e : Term L n) : Expr :=
  Untyped.subst (fun i => let (r,j) := L.address i; Erased.loc (L.name r) j) (erase e)

theorem observe_app (f x : Term L n) :
    observe (app f x) = Untyped.app (observe f) (observe x) := by
  unfold observe
  change Untyped.subst _ (Untyped.app (erase f) (erase x)) = _
  simp only [Untyped.subst,Untyped.app,TwoLevel.subst]
  open scoped TwoLevel in map_children Untyped.ops

theorem observe_op (p : Prim) : observe (L := L) (n := n) (op p) = Erased.op p := by
  unfold observe
  change Untyped.subst _ (Erased.op p) = _
  apply congrArg (Tree.node _)
  funext i
  cases i

theorem observe_ret (s T) (x : Term L n) : observe (ret s T x) = Erased.ret (observe x) := by
  rw [ret,observe_app]
  change Untyped.app (observe (L := L) (n := n) (op .pure)) _ = _
  rw [observe_op]
  rfl

private abbrev syntaxST := SystemF.ops ⊕ₛ WithST.ops

private def Stable : ∀ {i}, Tree syntaxST.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => boundary t → ∀ {v} (σ : TwoLevel.Images syntaxST u v),
      boundary (TwoLevel.subst syntaxST (s := .tm) (γ := (u,m)) (δ := (v,m))
        (σ,TwoLevel.var syntaxST) t)

private theorem type_boundary {u} (e : TwoLevel.Ty syntaxST u) : boundary e := by
  cases e; trivial

private theorem stable {i} (e : Tree syntaxST.container i) : Stable e := by
  induction e with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    unfold Stable
    intro bd v σ
    rcases a with a | a
    · exact ⟨trivial,fun j => nomatch j⟩
    change boundary (TwoLevel.subst syntaxST _ (syntaxST.node a c))
    unfold TwoLevel.subst
    erw [Signature.Action.run_node]
    rcases a with a | ((a | a) | a) <;> cases a <;> try exact False.elim bd.1
    all_goals refine ⟨trivial,?_⟩; intro j; cases j <;> dsimp only
    all_goals first
      | exact type_boundary _
      | (erw [Erased.liftTypes (m := m) σ (fun _ => 0) 0]
         first | exact ih true (bd.2 true) _ | exact ih false (bd.2 false) _)
      | (erw [Erased.liftTypes (m := m) σ (fun _ => 0) 1]; exact ih false (bd.2 false) _)
      | (erw [Erased.liftTypes (m := m) σ (fun _ => 1) 0]; exact ih () (bd.2 ()) _)

/-- Return the same erasure on success and a finite error derivation on failure. This segment
generates neither regions nor locations. -/
def Restored (e : Term L n) : Prop :=
  Fault L (.eval e) [] ∨
    ∃ k, n ≤ k ∧ ∃ v : Term L k, Eval L e [] v ∧ observe v = observe e ∧ boundary v

theorem Restored.value {v : Term L n} (h : Value v) (bd : boundary v) : Restored v :=
  .inr ⟨n,Nat.le_refl _,v,.value h,rfl,bd⟩

theorem Peel.restore {d : Term L k} {e : Term L n} (h : Peel L d e)
    (r : Restored d) : Restored e := by
  cases h with
  | tabs =>
    rcases r with err | ⟨j,le,v,ev,eq,bd⟩
    · exact .inl (.tabs err)
    · exact .inr ⟨j,by omega,v,.tabs le ev,eq,bd⟩
  | @tapp n t T =>
    rcases r with err | ⟨j,le,v,ev,eq,bd⟩
    · exact .inl (.underType T err)
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · by_cases ok : Value (SystemF.tapp v T)
      · refine .inr ⟨_,Nat.le_refl _,_,.typeArg T ev ok,eq,trivial,?_⟩
        intro p; cases p <;> first | exact bd | exact type_boundary _
      · exact .inl (.typeArg T ev ok)
    cases j with
    | zero => omega
    | succ j =>
      have bound : n ≤ j := by omega
      refine .inr ⟨j,bound,_,.specialize bound T ev,?_,?_⟩
      · unfold observe
        rw [Erased.erase_subst_types]
        exact eq
      exact stable v bd (v := fun _ => L.regions+j)
        (fun _ => instantiate (Nat.add_le_add_left bound L.regions) T)

private theorem value_app {f x : Term L n} (h : Callable f x)
    (v : value (observe (app f x)) = true) : Value (app f x) := by
  cases h with
  | partialApp h => exact h
  | _ => exact Bool.noConfusion (show false = true from v)

private theorem restore_app {f x : Term L n} (bd : boundary (app f x)) (hf : Restored f)
    (v : value (observe (app f x)) = true) : Restored (app f x) := by
  by_cases vf : Value f
  · by_cases call : Callable f x
    · exact .value (value_app call v) bd
    · exact .inl (.apply x (.value vf) call)
  rcases hf with err | ⟨k,le,g,ev,eq,bg⟩
  · exact .inl (.underApp x err)
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · by_cases call : Callable g x
    · have same : observe (app g x) = observe (app f x) := by rw [observe_app,eq,observe_app]
      refine .inr ⟨_,le,_,.function x le vf ev (.value (value_app call (same.symm ▸ v))),same,trivial,?_⟩
      intro p; cases p
      · exact bd.2 false
      · exact bg
    · exact .inl (.apply x ev call)
  · exact .inl (.openApp x lt ev)

variable {A : Type} {record : ∀ i, Erased.Config i → Erased.Config i → A → A}
  {a b : A} {s l m : Nat}

private def Goal (p : Phase) (i : Erased.Mode) (x : Erased.Config i)
    (_ : A) (_ : Erased.Config i) (_ : A) (L : Scope) (n : Nat) (e : Term L n) :=
  p = .begin → ∀ s, (⟨i,x⟩ : Sigma Erased.Config) = ⟨.eval,s,observe e⟩ →
    boundary e → value (observe e) = true → Restored e

/-- Ordinary evaluation already in final form after erasure. No typing hypothesis is needed. -/
theorem restore_value {e : Term L n} {z}
    (t : Requests record .begin .eval (s,observe e) a z b l m)
    (bd : boundary e) (v : value (observe e) = true) : Restored e := by
  suffices h : Goal .begin .eval (s,observe e) a z b L n e from h rfl s rfl bd v
  refine restore_induction Goal ?_ t L n e
  intro p i x a y b l k tree child L n e same hp s hx bd v
  cases e with
  | node op c =>
    rcases op with u | (op | ((op | op) | op))
    · have eq : (Tree.node (.inl u) c : Term L n) = var u := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq] at bd ⊢
      exact .value (.location u) bd
    · cases op with
      | lam =>
        have eq : (Tree.node _ c : Term L n) = lam (c true) (c false) := by
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        rw [eq] at bd ⊢
        exact .value (.lam _ _) bd
      | tabs =>
        have eq : (Tree.node _ c : Term L n) = tabs (c ()) := by
          apply congrArg (Tree.node _); funext j; cases j; rfl
        rw [eq]
        exact (Peel.tabs _).restore (same _ _ (.tabs _) hp s hx (bd.2 ()) v)
      | tapp =>
        have eq : (Tree.node _ c : Term L n) = tapp (c true) (c false) := by
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        rw [eq] at same ⊢
        exact (Peel.tapp _ _).restore (same _ _ (.tapp _ _) hp s hx (bd.2 true) v)
      | app =>
        have eq : (Tree.node _ c : Term L n) = app (c true) (c false) := by
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        rw [eq] at bd v hx ⊢
        apply restore_app bd _ v
        erw [observe_app] at hx v
        obtain ⟨_,_,_,_,sub,lt⟩ := tree.function hp hx
        refine child sub lt L n (c true) rfl s rfl (bd.2 true) ?_
        cases hv : value (observe (L := L) (n := n) (c true)) with
        | true => rfl
        | false => exact Bool.noConfusion (v.symm.trans (app_not_value hv _))
    · cases op
      have eq : (Tree.node _ c : Term L n) = Fix.fix := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq] at bd ⊢
      exact .value (.head .fix) bd
    · cases op with
      | op p =>
        have eq : (Tree.node _ c : Term L n) = ST.op p := by
          apply congrArg (Tree.node _); funext j; cases j
        rw [eq] at bd ⊢
        exact .value (.head (.prim p)) bd
    · cases op with
      | run | hide => exact False.elim bd.1
      | seq => exact Bool.noConfusion (show false = true from v)
      | getST =>
        have eq : (Tree.node _ c : Term L n) = Runtime.getST := by
          apply congrArg (Tree.node _); funext j; cases j
        rw [eq] at bd ⊢
        exact .value (.head .get) bd
      | setST =>
        have eq : (Tree.node _ c : Term L n) = Runtime.setST := by
          apply congrArg (Tree.node _); funext j; cases j
        rw [eq] at bd ⊢
        exact .value (.head .set) bd

private theorem pure_of_action {r : Fin L.regions} {e : Term L n} (act : Action r e)
    (v : ready (.exec (L.name r)) (s,h,observe e) = true) :
    ∃ T x, e = ret (region L r) T x := by
  cases act with
  | pure T x => exact ⟨T,x,rfl⟩
  | _ => exact Bool.noConfusion (show false = true from v)

/-- Final forms of erased ST execution. Check the number of type variables received from ordinary
evaluation and the action's state type. Return the store unchanged on success. -/
theorem restore_pure (r : Fin L.regions) (g : Heap L n) {e : Term L n} {h z}
    (t : Requests record .begin (.exec (L.name r)) (s,h,observe e) a z b l m)
    (bd : boundary e) (v : ready (.exec (L.name r)) (s,h,observe e) = true) :
    Fault L (.exec r g e) [] ∨
      ∃ x, Exec L r g e [] g x ∧ Erased.ret (observe x) = observe e := by
  have hv : value (observe e) = true := by
    simp only [ready] at v
    unfold value
    cases he : form (observe e) <;> rw [he] at v <;> try contradiction
    case app f x =>
      dsimp only at v ⊢
      cases hf : form f <;> rw [hf] at v <;> try contradiction
      case prim p => cases p <;> first | rfl | contradiction
  by_cases ve : Value e
  · by_cases act : Action r e
    · obtain ⟨T,x,rfl⟩ := pure_of_action act v
      exact .inr ⟨x,.pure _ _ _ _,(observe_ret _ _ _).symm⟩
    · exact .inl (.action r g (.value ve) act)
  obtain ⟨_,_,_,_,sub,_⟩ := t.ordinary
  rcases restore_value sub bd hv with err | ⟨k,le,u,ev,eq,_⟩
  · exact .inl (.ordinary r g err)
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · by_cases act : Action r u
    · rw [← eq] at v
      obtain ⟨T,x,rfl⟩ := pure_of_action act v
      exact .inr ⟨x,.ordinary ve ev (.pure _ _ _ _),(observe_ret _ _ _).symm.trans eq⟩
    · exact .inl (.action r g ev act)
  · exact .inl (.openAction r g lt ev)

end Languages.SystemF.WithST.Demand
