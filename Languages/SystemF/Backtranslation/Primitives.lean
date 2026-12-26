import Languages.SystemF.Backtranslation.Handler

/-! §8.1. Actions receive a dispatcher and a continuation. Reduce references to the point where
they take a selector argument, separating reference evaluation from component selection. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "L" => Untyped.lam
local notation "V" => Untyped.var (E := target)
local notation "cl" => Untyped.subst
local notation "E" => WithFix.erase

-- Erase by the syntax of typed operations without unfolding syntax trees inside substitutions.
local macro "erase_action " p:ident : tactic =>
  `(tactic| simp only [$p:ident,fields,idAt,operation,WithFix.erase_lam,
    WithFix.erase_tabs,WithFix.erase_tapp,WithFix.erase_app,WithFix.erase_var,WithFix.erase_closed])

theorem unit_case (x y : Expr) : More (E unitCase ◃ x ◃ y) (x ◃ y) := by
  rw [← lift_zero (E unitCase)]
  erase_action unitCase
  refine (beta₂ Fin.elim0 _ x y).after ?_
  rw [subst_app]; exact .refl

theorem unit_action (y : Expr) : Head (E WithFix.identity ◃ y) y :=
  .cons (Local.beta 0 (V 0) y) .refl

theorem bool_case (x y z : Expr) : More (E boolCase ◃ x ◃ y ◃ z) (x ◃ y ◃ z) := by
  rw [← lift_zero (E boolCase)]
  erase_action boolCase
  refine (beta₃ Fin.elim0 _ x y z).after ?_
  rw [subst_app,subst_app]; exact .refl

theorem bool_action (b : Bool) : Choice b (E (trueOrFalse b)) := by
  intro x y
  rw [← lift_zero (E (trueOrFalse b))]
  erase_action trueOrFalse
  cases b <;> exact (beta₂ Fin.elim0 _ x y).steps

theorem pure_action (x k : Expr) :
    Head (E pureAction ◃ x ◃ newCell ◃ k) (k ◃ x) := by
  rw [← lift_zero (E pureAction)]
  erase_action pureAction
  refine (beta₃ Fin.elim0 _ x newCell k).steps.trans ?_
  rw [subst_app]; exact .refl

theorem new_action (x k : Expr) :
    Head (E newAction ◃ x ◃ newCell ◃ k) (newCell ◃ x ◃ k) := by
  rw [← lift_zero (E newAction)]
  erase_action newAction
  refine (beta₃ Fin.elim0 _ x newCell k).steps.trans ?_
  rw [subst_app,subst_app]; exact .refl

private theorem four (b : Term 4) (x y z k : Expr) :
    Head (L (L (L (L b))) ◃ x ◃ y ◃ z ◃ k)
      (cl (snoc (snoc (snoc (snoc Fin.elim0 x) y) z) k) b) := by
  rw [← lift_zero (L (L (L (L b))))]
  exact (arg (beta₃ Fin.elim0 (L b) x y z).steps k).trans (beta _ _ _).steps

theorem bind_action (x f k : Expr) :
    ∃ c, Head (E bindAction ◃ x ◃ f ◃ newCell ◃ k) (x ◃ newCell ◃ c) ∧
      ∀ y, More (c ◃ y) (f ◃ y ◃ newCell ◃ k) := by
  erase_action bindAction
  refine ⟨?_,(four _ x f newCell k).trans ?_,?_⟩
  case refine_2 => rw [subst_app,subst_app]; exact .refl
  intro y
  refine (beta _ _ y).after ?_
  simp only [subst_app]; exact .refl

theorem read_action (x : Expr) :
    ∃ c, Head (E readAction ◃ x) (x ◃ c) ∧
      ∀ i rd wr k, Head (c ◃ i ◃ rd ◃ wr ◃ newCell ◃ k) (rd ◃ k) := by
  rw [← lift_zero (E readAction)]
  erase_action readAction
  refine ⟨?_,(beta Fin.elim0 _ x).steps.trans ?_,?_⟩
  case refine_2 => rw [subst_app]; exact .refl
  intro i rd wr k
  refine (arg (arg (beta₃ _ _ i rd wr).steps newCell) k).trans ?_
  refine (beta₂ _ _ newCell k).steps.trans ?_
  rw [subst_app]; exact .refl

theorem write_action (x y : Expr) :
    ∃ c, Head (E writeAction ◃ x ◃ y) (x ◃ c) ∧
      ∀ i rd wr k, Head (c ◃ i ◃ rd ◃ wr ◃ newCell ◃ k) (wr ◃ y ◃ (k ◃ E WithFix.identity)) := by
  rw [← lift_zero (E writeAction)]
  erase_action writeAction
  refine ⟨?_,(beta₂ Fin.elim0 _ x y).steps.trans ?_,?_⟩
  case refine_2 => rw [subst_app]; exact .refl
  intro i rd wr k
  refine (arg (arg (beta₃ _ _ i rd wr).steps newCell) k).trans ?_
  refine (beta₂ _ _ newCell k).steps.trans ?_
  simp only [subst_app,Untyped.subst_lam]
  exact .refl

theorem modify_action (x f : Expr) :
    More (E modifyAction ◃ x ◃ f)
      (E bindAction ◃ (E readAction ◃ x) ◃
        L (lift 1 (E writeAction) ◃ lift 1 x ◃ (lift 1 f ◃ V 0))) := by
  rw [← lift_zero (E modifyAction)]
  erase_action modifyAction
  refine (beta₂ Fin.elim0 _ x f).after ?_
  simp only [subst_app,sub_lift,lift_zero,Untyped.subst_lam]
  have rename (x : Expr) : Untyped.rename Fin.castSucc x = lift 1 x := by
    rw [← TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (Untyped.rename Fin.castSucc x)]
    exact (Untyped.subst_rename Fin.castSucc Untyped.var x).trans
      (congrArg (fun f : Fin 0 → Term 1 => cl f x) (funext fun i => nomatch i))
  rw [← rename x,← rename f]
  exact .refl

end Languages.SystemF.WithST.NoStrict.Replay
