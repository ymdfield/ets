import Languages.SystemF.Backtranslation.Operations
import Languages.SystemF.Backtranslation.Prefix

/-! Church numeral iteration preserves predicates closed backward under head reduction at each
stage. Comparison correctness extends only to reaching the chosen branch, without requiring
its convergence. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding ST.Erased Replay
local infixl:70 " ◃ " => Untyped.app
local notation "L" => Untyped.lam
local notation "V" => Untyped.var (E := target)
local notation "cl" => Untyped.subst

theorem beta {m} (σ : Fin m → Expr) (b : Term (m+1)) (x : Expr) :
    More (cl σ (L b) ◃ x) (cl (snoc σ x) b) := by
  rw [Untyped.subst_lam]
  refine ⟨_,Local.beta _ _ _,?_⟩
  rw [Untyped.subst_subst]
  suffices cl (fun _ : Fin 1 => x) ∘ Untyped.liftSub 1 σ = snoc σ x by
    rw [this]; exact .refl
  funext i
  cases i using Fin.lastCases with
  | last => simp only [Function.comp_apply,Untyped.liftSub,addCases_one,snoc_last]; rfl
  | cast j =>
    simp only [Function.comp_apply,Untyped.liftSub,addCases_one,snoc_castSucc,Untyped.subst_rename]
    refine Eq.trans ?_ (TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (σ j))
    exact congrArg (fun f : Fin 0 → Expr => cl f (σ j)) (funext fun i => nomatch i)

theorem beta₂ {m} (σ : Fin m → Expr) (b : Term (m+2)) (x y : Expr) :
    More (cl σ (L (L b)) ◃ x ◃ y) (cl (snoc (snoc σ x) y) b) :=
  ((beta σ _ x).arg y).after (beta _ _ y).steps

theorem beta₃ {m} (σ : Fin m → Expr) (b : Term (m+3)) (x y z : Expr) :
    More (cl σ (L (L (L b))) ◃ x ◃ y ◃ z) (cl (snoc (snoc (snoc σ x) y) z) b) :=
  ((beta₂ σ _ x y).arg z).after (beta _ _ z).steps

def Numeral (n : Nat) (x : Expr) :=
  ∀ (P : Nat → Expr → Prop) (f z : Expr),
    (∀ {i a b}, Head a b → P i b → P i a) →
    P 0 z → (∀ {i q}, P i q → P (i+1) (f ◃ q)) → P n (x ◃ f ◃ z)

def Choice (b : Bool) (x : Expr) := ∀ u v : Expr, Head (x ◃ u ◃ v) (if b then u else v)

theorem Numeral.before {n x y} (s : Head x y) (h : Numeral n y) : Numeral n x :=
  fun P f z back a b => back (arg (arg s f) z) (h P f z back a b)

theorem Choice.before {b x y} (s : Head x y) (h : Choice b y) : Choice b x :=
  fun u v => (arg (arg s u) v).trans (h u v)

section
local notation "E" => WithFix.erase

private theorem pred_spec {n x} (h : Numeral n x) (σ : Fin 2 → Expr) :
    Numeral (n-1) (cl σ (E predecessor) ◃ x) := by
  simp only [predecessor,WithFix.erase_lam,WithFix.erase_tabs,WithFix.erase_app,
    WithFix.erase_tapp,WithFix.erase_var]
  intro P f z back base step
  let δ := snoc (snoc (snoc σ x) f) z
  let s := cl δ (L (L (V 6 ◃ (V 5 ◃ V 3))))
  let k := cl δ (L (V 4))
  let id₀ := cl δ (L (V 5))
  have a := beta₃ σ (V 2 ◃ L (L (V 6 ◃ (V 5 ◃ V 3))) ◃ L (V 4) ◃ L (V 5)) x f z
  rw [subst_app,subst_app,subst_app] at a
  refine back a.steps ?_
  let Q := fun i g => P i (g ◃ f) ∧ P (i-1) (g ◃ id₀)
  suffices Q n (x ◃ s ◃ k) from this.2
  refine h Q s k ?_ ?_ ?_
  · intro i a b t p; exact ⟨back (arg t f) p.1,back (arg t id₀) p.2⟩
  · exact ⟨back (beta δ (V 4) f).steps base,back (beta δ (V 4) id₀).steps base⟩
  · intro i q p
    have t (w : Expr) : Head (s ◃ q ◃ w) (w ◃ (q ◃ f)) := by
      have r := beta₂ δ (V 6 ◃ (V 5 ◃ V 3)) q w
      rw [subst_app,subst_app] at r
      exact r.steps
    exact ⟨back (t f) (step p.1),back ((t id₀).trans (beta δ (V 5) (q ◃ f)).steps) p.1⟩

private theorem atLeast_spec {a b} {σ : Fin 2 → Expr} {i j}
    (ha : Numeral a (σ i)) (hb : Numeral b (σ j)) :
    Choice (decide (b ≤ a)) (cl σ (E (atLeast i j))) := by
  have sub := ha (fun k => Numeral (b-k)) (cl σ (E predecessor)) (σ j)
    (fun t p => Numeral.before t p) hb (by
      intro k x h; rw [← Nat.sub_sub]; exact pred_spec h σ)
  simp only [atLeast,WithFix.erase_lam,WithFix.erase_tabs,WithFix.erase_app,
    WithFix.erase_tapp,WithFix.erase_var,subst_app,← Nat.sub_eq_zero_iff_le]
  refine sub (fun k => Choice (decide (k = 0))) _ _ (fun t p => Choice.before t p) ?_ ?_
  · exact fun u v => (beta₂ σ (V 2) u v).steps
  · intro _ q _ u v; exact (beta₃ σ (V 4) q u v).steps

theorem equalNumber_spec {a b x y} (hx : Numeral a x) (hy : Numeral b y) :
    Choice (a == b) (WithFix.erase equalNumber ◃ x ◃ y) := by
  let σ := snoc (snoc Fin.elim0 x) y
  rw [← lift_zero (E equalNumber)]
  simp only [equalNumber,WithFix.erase_lam,WithFix.erase_tabs,WithFix.erase_app,
    WithFix.erase_tapp,WithFix.erase_var]
  have e := beta₂ (m := 0) Fin.elim0 (E (atLeast 0 1) ◃ E (atLeast 1 0) ◃ L (L (V 3))) x y
  rw [subst_app,subst_app] at e
  refine Choice.before e.steps ?_
  have t := atLeast_spec (σ := σ) (i := 0) (j := 1) hx hy (cl σ (E (atLeast 1 0))) (cl σ (L (L (V 3))))
  refine Choice.before t ?_
  by_cases h : b ≤ a
  · rw [ite_eq_left (decide_eq_true h),show (a == b) = decide (a ≤ b) by
      apply Bool.eq_iff_iff.mpr; simp; omega]
    exact atLeast_spec (σ := σ) (i := 1) (j := 0) hy hx
  · rw [ite_eq_right (by simp [h]),show (a == b) = false by simp; omega]
    exact fun u v => (beta₂ σ (V 3) u v).steps
end

/-- Extract all three reference components without evaluating the read or write functions or the
stored value. -/
def Fields (x id rd wr : Expr) :=
  ∀ c : Expr, Head (x ◃ c) (c ◃ id ◃ rd ◃ wr)

theorem compare_start (x y : Expr) :
    ∃ c, Head (WithFix.erase compareRefs ◃ x ◃ y) (x ◃ c) ∧
      ∀ i r w, ∃ d, Head (c ◃ i ◃ r ◃ w) (y ◃ d) ∧
        ∀ j r' w', Head (d ◃ j ◃ r' ◃ w') (WithFix.erase equalNumber ◃ i ◃ j) := by
  let σ := snoc (snoc Fin.elim0 x) y
  let body : Term 8 := lift 8 (WithFix.erase equalNumber) ◃ V 2 ◃ V 5
  let inner : Term 5 := V 1 ◃ L (L (L body))
  let outer : Term 2 := V 0 ◃ L (L (L inner))
  have eq : WithFix.erase compareRefs = L (L outer) := by
    simp only [compareRefs,fields,WithFix.erase_lam,WithFix.erase_tabs,WithFix.erase_app,
      WithFix.erase_tapp,WithFix.erase_var,WithFix.erase_closed]
    rfl
  rw [eq,← lift_zero (L (L outer))]
  refine ⟨cl σ (L (L (L inner))),?_,?_⟩
  · have h := beta₂ Fin.elim0 outer x y
    unfold outer at h; rw [subst_app] at h; exact h.steps
  intro i r w
  let δ := snoc (snoc (snoc σ i) r) w
  refine ⟨cl δ (L (L (L body))),?_,?_⟩
  · have h := beta₃ σ inner i r w
    unfold inner at h; rw [subst_app] at h; exact h.steps
  intro j r' w'
  let ε := snoc (snoc (snoc δ j) r') w'
  refine (beta₃ δ body j r' w').steps.trans ?_
  change Head (cl ε body) _
  unfold body
  rw [subst_app,subst_app,sub_lift,lift_zero]
  exact .refl

theorem compareRefs_spec {a b x y i j r w r' w'}
    (left : Fields x i r w) (right : Fields y j r' w')
    (hi : Numeral a i) (hj : Numeral b j) :
    Choice (a == b) (WithFix.erase compareRefs ◃ x ◃ y) := by
  obtain ⟨c,h,u⟩ := compare_start x y
  obtain ⟨d,t,v⟩ := u i r w
  exact Choice.before (h.trans ((left c).trans (t.trans ((right d).trans (v j r' w')))))
    (equalNumber_spec hi hj)

/-- The comparison root rule selects the same branch as the back-translation comparing addresses
alone. -/
theorem comparison {z : State} {A next r i t j} {x y a b rd wr rd' wr'}
    (E : Ctx WithST.dyn.Frame .eval .eval)
    (ok : OK WithST .eval z A)
    (steps : WithST.dyn.Steps .eval z
      (plug (C := WithST.dyn.Config) (Frame := WithST.dyn.Frame) WithST.dyn.fill E
        (next,eqSTRef (loc r i) (loc t j))))
    (left : Fields x a rd wr) (right : Fields y b rd' wr')
    (hi : Numeral i a) (hj : Numeral j b) :
    Choice (r == t && i == j) (WithFix.erase compareRefs ◃ x ◃ y) := by
  rw [comparison_isolated E ok steps,beq_self_eq_true,Bool.true_and]
  exact compareRefs_spec left right hi hj

end Languages.SystemF.WithST.NoStrict
