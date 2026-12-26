import Languages.SystemF.Backtranslation.Prefix

/-! When the function is a value but the application is not, identify applicable function shapes
from a root rule or evaluation demand. If the scrutinee is a value, the root rule premises
also follow. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ST.Erased Demand
local infixl:70 " ◃ " => Untyped.app

inductive Call : Expr → Prop where
  | beta (b) : Call (Untyped.lam b)
  | fix : Call Fix.erased
  | enter : Call (op .runST)
  | unit (e) : Call (op .caseUnit ◃ e)
  | bool (e x) : Call (op .caseBool ◃ e ◃ x)
  | read : Call (op .readSTRef)
  | write (e) : Call (op .writeSTRef ◃ e)
  | compare (e) : Call (op .eqSTRef ◃ e)
  | modify (e) : Call (op .modifySTRef ◃ e)
  | strict (e) : Call (op .modifySTRef' ◃ e)

variable {n r i : Nat} {f e x y : Expr}
private def Accepted (e : Expr) : Prop :=
  match form e with
  | .app f x => Call f ∧
    match form f with
    | .prim .readSTRef => ∃ r i, x = loc r i
    | .app g a => match form g with
      | .prim .caseUnit => a = op .unitVal
      | .prim .writeSTRef => ∃ r i, a = loc r i
      | .prim .eqSTRef => (∃ r i, a = loc r i) ∧ ∃ r i, x = loc r i
      | .app u b => match form u with
        | .prim .caseBool => ∃ t, b = op (.boolVal t)
        | _ => True
      | _ => True
    | _ => True
  | _ => True

private theorem accepts {z w : State} (t : WithST.dyn.root .eval z w) : Accepted z.2 := by
  rcases t with ⟨h | h⟩ | h <;> cases h
  all_goals first
    | exact ⟨.beta _,trivial⟩
    | exact ⟨.fix,trivial⟩
    | exact ⟨.unit _,rfl⟩
    | exact ⟨.bool _ _,_,rfl⟩
    | exact ⟨.enter,trivial⟩
    | exact ⟨.read,_,_,rfl⟩
    | exact ⟨.write _,_,_,rfl⟩
    | exact ⟨.modify _,trivial⟩
    | exact ⟨.strict _,trivial⟩
    | exact ⟨.compare _,⟨_,_,rfl⟩,_,_,rfl⟩
    | trivial

private theorem from_form {e : Expr} (h : form e = .app f x) : e = f ◃ x := by
  have s := source_form e; rw [h] at s; exact s

private theorem from_op {e : Expr} {p} (h : form e = .prim p) : e = op p := by
  have s := source_form e; rw [h] at s; exact s

theorem Safe.call (h : Safe .eval (n,f ◃ x)) (vf : value f = true)
    (no : value (f ◃ x) = false) : Call f := by
  by_cases nil : focus .eval (n,f ◃ x) = none
  · obtain ⟨_,t⟩ := h.root no (by rw [nil]; intros; contradiction)
    exact (show Call f ∧ _ from accepts t).1
  simp only [focus,show form (f ◃ x) = .app f x from rfl,vf,↓reduceIte] at nil
  split at nil
  · rename_i a; rw [from_op a]; exact .read
  · rename_i g a e; rw [from_form e]
    split at nil
    · rename_i t; rw [from_op t]; exact .unit _
    · rename_i t; rw [from_op t]; exact .write _
    · rename_i t; rw [from_op t]; exact .compare _
    · rename_i u b t; rw [from_form t]
      split at nil
      · rename_i v; rw [from_op v]; exact .bool _ _
      · contradiction
    · contradiction
  · contradiction

theorem Safe.unit (h : Safe .eval (n,caseUnit e x)) (v : value e = true) : e = op .unitVal := by
  obtain ⟨_,t⟩ := h.root rfl (by intro p hp; cases hp; exact v)
  exact (show Call _ ∧ e = op .unitVal from accepts t).2

theorem Safe.bool (h : Safe .eval (n,caseBool e x y)) (v : value e = true) :
    ∃ b, e = op (.boolVal b) := by
  obtain ⟨_,t⟩ := h.root rfl (by intro p hp; cases hp; exact v)
  exact (show Call _ ∧ (∃ b, e = op (.boolVal b)) from accepts t).2

theorem Safe.read (h : Safe .eval (n,readSTRef e)) (v : value e = true) :
    ∃ r i, e = loc r i := by
  obtain ⟨_,t⟩ := h.root rfl (by intro p hp; cases hp; exact v)
  exact (show Call _ ∧ (∃ r i, e = loc r i) from accepts t).2

theorem Safe.write (h : Safe .eval (n,writeSTRef e x)) (v : value e = true) :
    ∃ r i, e = loc r i := by
  obtain ⟨_,t⟩ := h.root rfl (by intro p hp; cases hp; exact v)
  exact (show Call _ ∧ (∃ r i, e = loc r i) from accepts t).2

theorem Safe.left (h : Safe .eval (n,eqSTRef e x)) (v : value e = true) :
    ∃ r i, e = loc r i := by
  by_cases l : ∃ r i, form e = .location r i
  · obtain ⟨r,i,w⟩ := l
    have a := source_form e; rw [w] at a; exact ⟨r,i,a⟩
  obtain ⟨_,t⟩ := h.root rfl (by
    intro p hp
    change (match form e with
      | .location r i => some (part (.eqRight r i) (n,x))
      | _ => some (part (.eqLeft x) (n,e))) = some p at hp
    split at hp
    · rename_i a; exact False.elim (l ⟨_,_,a⟩)
    · cases hp; exact v)
  exact (show Call _ ∧ (∃ r i, e = loc r i) ∧ _ from accepts t).2.1

theorem Safe.right (h : Safe .eval (n,eqSTRef (loc r i) x)) (v : value x = true) :
    ∃ j, x = loc r j := by
  obtain ⟨_,t⟩ := h.root rfl (by intro p hp; cases hp; exact v)
  obtain ⟨s,j,rfl⟩ := (show Call _ ∧ _ ∧ (∃ s j, x = loc s j) from accepts t).2.2
  have eq := (h .refl).2 (.root (.inr (.compare _ _ _ _ _)))
  change (true && (r == s)) = true at eq
  have : r = s := by simpa using eq
  subst s; exact ⟨_,rfl⟩

end Languages.SystemF.WithST.NoStrict.Replay
