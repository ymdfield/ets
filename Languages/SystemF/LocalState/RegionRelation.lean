import Languages.SystemF.LocalState.Operations
import ExtensibleTypeSystem.Libraries.Fresh

/-! §5. Use a partial bijection on region IDs. Both sides allocate addresses successively at the
end of the store. Only on the left, `skip` admits a computation consuming exactly one fresh
region and returning to a closed term. Free variable substitution leaves this computation
unchanged even when duplicated under a lambda. -/
namespace Languages.SystemF.WithST.Region
open ETS ETS.Binding ST.Erased
local notation "ap" => Untyped.app
local notation "sub" => Untyped.subst
local notation "Σᵤ" => (Untyped.ops ⊕ₛ target)

open ETS.Fresh
variable {W V : Names} {n m k : Nat}

/-- Count lambda bodies too, since the term remaining after a write occurs in the continuation of
`bind`. -/
def weight : ∀ {i}, Tree Σᵤ.container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => weight (c true) + weight (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl .lam)) c => weight (c ()) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) c => weight (c true) + weight (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) c => weight (c none) + 1
  | _, _ => 1
termination_by structural _ t => t

def LocalResult (p y : Expr) :=
  issued 0 y ∧ weight y < weight (ap (op .runST) p) ∧
    ∀ n, WithST.dyn.Steps .eval (n+1,run n Local.empty p) (n+1,y)

inductive Rel (W : Names) : ∀ {m}, Term m → Term m → Prop where
  | var {m : Nat} (i : Fin m) : Rel W (Untyped.var i) (Untyped.var i)
  | lam {m : Nat} {a b : Term (m+1)} : Rel W a b → Rel W (Untyped.lam a) (Untyped.lam b)
  | app {m : Nat} {a b x y : Term m} : Rel W a b → Rel W x y → Rel W (ap a x) (ap b y)
  | fix {m : Nat} : Rel W (m := m) Fix.erased Fix.erased
  | prim {m : Nat} (p) : Rel W (m := m) (op p) (op p)
  | get {m : Nat} : Rel W (m := m) getST getST
  | set {m : Nat} : Rel W (m := m) setST setST
  | loc {m r t : Nat} (i) : W r t → Rel W (m := m) (loc r i) (loc t i)
  | seq {m : Nat} {a b x y : Term m} : Rel W a b → Rel W x y → Rel W (seq a x) (seq b y)
  | run {m r t k : Nat} {a b : Term m} {h g : Fin k → Term m} :
      W r t → (∀ i, Rel W (h i) (g i)) → Rel W a b →
      Rel W (run r ⟨k,h⟩ a) (run t ⟨k,g⟩ b)
  | skip {m : Nat} {p y : Expr} : LocalResult p y → Rel W (ap (op .runST) (lift m p)) (lift m y)

namespace Rel
variable {x y : Term m}

private def SelfAt (W : Names) : ∀ {i}, Tree Σᵤ.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => ∀ e : u = fun _ => 0, issued 0 t →
      let a := Eq.rec (motive := fun v _ => TwoLevel.Tm Σᵤ v m) t e
      Rel W a a

private theorem selfAt {i} (t : Tree Σᵤ.container i) : SelfAt W t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    intro e h
    subst u
    change Rel W (Tree.node a c) (Tree.node a c)
    rcases a with i | a | a | a
    · have eq : (Tree.node (.inl i) c : Term m) = Untyped.var (E := target) i := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]; exact .var _
    · cases a with
      | lam => exact .lam (ih () rfl (h.2 ()))
      | app =>
        have eq : (Tree.node (.inr (.inl .app)) c : Term m) = ap (c true) (c false) := by
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        rw [eq]; exact .app (ih true rfl (h.2 true)) (ih false rfl (h.2 false))
    · cases a
      have eq : (Tree.node (.inr (.inr (.inl .fix))) c : Term m) = Fix.erased (E := target) (m := m) := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]; exact .fix
    · cases a
      case run | loc => exact False.elim (Nat.not_lt_zero _ h.1)
      case seq =>
        have eq : (Tree.node (.inr (.inr (.inr .seq))) c : Term m) = ST.Erased.seq (c true) (c false) := by
          apply congrArg (Tree.node _); funext j; cases j <;> rfl
        rw [eq]; exact .seq (ih true rfl (h.2 true)) (ih false rfl (h.2 false))
      all_goals
        have eq : c = ⟪⟫ := by funext j; cases j
        rw [eq]
        first | exact .prim _ | exact .get | exact .set

theorem refl (h : issued 0 x) : Rel W x x := selfAt (W := W) x rfl h

theorem mono (h : Rel W x y) (ext : Extends W V) : Rel V x y := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ f a => exact .app f a
  | fix => exact .fix
  | prim => exact .prim _
  | get => exact .get
  | set => exact .set
  | loc i r => exact .loc i (ext r)
  | seq _ _ a b => exact .seq a b
  | run r _ _ h a => exact .run (ext r) h a
  | skip s => exact .skip s

private theorem sub_seq (σ : Fin m → Term k) (a b : Term m) :
    sub σ (ST.Erased.seq a b) = ST.Erased.seq (sub σ a) (sub σ b) := by
  apply congrArg (Tree.node _); funext j; cases j <;> erw [TwoLevel.lift_term_zero] <;> rfl

private theorem sub_run (σ : Fin m → Term k) (r) (h : Heap m) (a : Term m) :
    sub σ (ST.Erased.run r h a) = ST.Erased.run r ⟨h.1,sub σ ∘ h.2⟩ (sub σ a) := by
  apply congrArg (Tree.node _); funext j
  change Option (Fin h.1) at j
  cases j <;> erw [TwoLevel.lift_term_zero] <;> rfl

private theorem sub_get (σ : Fin m → Term k) : sub σ getST = getST := by
  apply congrArg (Tree.node _); funext j; cases j

private theorem sub_set (σ : Fin m → Term k) : sub σ setST = setST := by
  apply congrArg (Tree.node _); funext j; cases j

private theorem parallel : Untyped.Parallel (Rel W) := by
  intro P point up m k x y σ τ h s
  induction h generalizing k with
  | var i => exact point s i
  | lam _ ih => rw [Untyped.subst_lam,Untyped.subst_lam]; exact .lam (ih (up s))
  | app _ _ f a => rw [subst_app,subst_app]; exact .app (f s) (a s)
  | fix => rw [sub_fix,sub_fix]; exact .fix
  | prim => rw [subst_op,subst_op]; exact .prim _
  | get => rw [sub_get,sub_get]; exact .get
  | set => rw [sub_set,sub_set]; exact .set
  | loc i r => rw [subst_loc,subst_loc]; exact .loc i r
  | seq _ _ a b => rw [sub_seq,sub_seq]; exact .seq (a s) (b s)
  | run r _ _ heap a => rw [sub_run,sub_run]; exact .run r (fun i => heap i s) (a s)
  | skip t => rw [subst_app,subst_op,sub_lift,sub_lift]; exact .skip t

theorem subst (h : Rel W x y) {σ τ : Fin m → Term k} (s : ∀ i, Rel W (σ i) (τ i)) :
    Rel W (sub σ x) (sub τ y) := parallel.substitute (fun i => .var i) h s

end Rel
end Languages.SystemF.WithST.Region
