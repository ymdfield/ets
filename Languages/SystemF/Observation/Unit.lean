import Languages.SystemF.Observation.Fix
import Languages.SystemF.LocalState.Operations

/-! Since `WithFix` treats type abstractions as values, type erasure does not preserve convergence
of arbitrary closed terms. Observe Church-encoded unit `U` with `q @U id`. If evaluation of
`q @α x : α` terminates, it must end at `x`. When a type β-step disappears, the number of type
abstractions and type applications remaining in function position decreases. -/
namespace Languages.SystemF.WithFix
open ETS ETS.Binding ST.Erased
local notation "ι" => Signature.extendRight ST.ops
local notation "T" => Closed Fix.ops
local notation "Step" => WithFix.dyn.Step ()
local notation "Done" => WithFix.dyn.Converges ()
local notation "E" => WithST.dyn.Step Mode.eval
local notation "ap" => Untyped.app

variable {n m : Nat}

abbrev erase (e : Tm Fix.ops n m) := compile (ι e)

theorem erase_var (i : Fin m) : erase (var (n := n) i) = Untyped.var i := rfl
theorem erase_lam (A : Ty Fix.ops n) (e : Tm Fix.ops n (m+1)) :
    erase (lam A e) = Untyped.lam (erase e) := rfl
theorem erase_app (f x : Tm Fix.ops n m) :
    erase (app f x) = ap (erase f) (erase x) := rfl
theorem erase_tabs (e : Tm Fix.ops (n+1) m) : erase (tabs e) = erase e := rfl
theorem erase_tapp (f : Tm Fix.ops n m) (B) : erase (tapp f B) = erase f := rfl

theorem erase_sub {k l} (σ : Fin n → Ty Fix.ops k) (s : Fin m → Tm Fix.ops k l)
    (e : Tm Fix.ops n m) :
    erase (subst σ s e) = Untyped.subst (erase ∘ s) (erase e) := by
  unfold erase subst
  erw [TwoLevel.extendRight_subst ST.ops]
  exact WithST.compile_subst (ι ∘ σ) (ι ∘ s) (ι e)

/-- For terms without term variables, type substitution does not affect erasure. -/
theorem erase_closed {p} (σ : Fin p → Ty Fix.ops n) (q : Tm Fix.ops p 0) :
    erase (subst σ Fin.elim0 q : Tm Fix.ops n m) = WithST.lift m (erase q) := by
  rw [erase_sub]
  exact congrArg (fun t : Fin 0 → Term m => Untyped.subst t (erase q)) (funext fun i => nomatch i)

private def rank : ∀ {i}, Tree (SystemF.ops ⊕ₛ Fix.ops).container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => rank (c true)
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) c => rank (c true) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl .tabs)) c => rank (c ()) + 1
  | _, _ => 0
termination_by structural _ t => t

private theorem rank_sub {Γ : Env Fix.ops n m} {e A} (h : parts.Has Γ e A) :
    ∀ {k} (σ : Fin n → Ty Fix.ops k), rank (subst σ var e) = rank e := by
  refine parts.induct (P := fun {n _} _ e _ => ∀ {k} (σ : Fin n → Ty Fix.ops k),
    rank (subst σ var e) = rank e) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ ⟨_,_,_,⟨rfl⟩⟩ _ _ _ _; rfl
  · intros; rfl
  · intro _ _ _ _ _ _ _ _ _; rw [parts.subst_lam]; rfl
  · intro _ _ _ _ _ _ _ _ ih _ _ σ; rw [parts.subst_app]; exact ih σ
  · intro _ _ _ _ _ ih _ σ
    rw [parts.subst_tabs]
    exact congrArg (· + 1) (ih (parts.liftSub σ))
  · intro _ _ _ _ _ _ ih _ σ; rw [parts.subst_tapp]; exact congrArg (· + 1) (ih σ)

private abbrev close (θ : Fin n → Ty Fix.ops 0) (s : Fin m → T) (e : Tm Fix.ops n m) :=
  subst θ s e
private abbrev run (τ : Fin m → Expr) (e : Tm Fix.ops n m) := Untyped.subst τ (erase e)

private def Move (e d : Tm Fix.ops n m) :=
  (∀ θ s, Step (close θ s e) (close θ s d)) ∧
    ((rank d < rank e ∧ ∀ τ, run τ e = run τ d) ∨ ∀ τ, E (0,run τ e) (0,run τ d))

private def Head (Γ : Env Fix.ops n m) (e : Tm Fix.ops n m) (A : Ty Fix.ops n) :=
  (∃ B b, e = lam B b) ∨ (∃ b, e = tabs b) ∨ e = Fix.fix ∨ (∃ B, e = tapp Fix.fix B) ∨
  (∃ i j, e = var i ∧ A = tvar j) ∨ ∃ d, parts.Has Γ d A ∧ Move e d

private theorem run_app (τ : Fin m → Expr) (f x : Tm Fix.ops n m) :
    run τ (app f x) = ap (run τ f) (run τ x) := WithST.subst_app _ _ _

/-- Evaluation of an open term can also demand a free variable. `N` describes what happens
at such a head and propagates through the two kinds of application. A variable of abstract
type cannot be applied and can be reported directly. -/
theorem openHead {j} : Derives parts.rules j →
    match j with
    | .has (n := n) (m := m) Γ e A => ∀ (N : Tm Fix.ops n m → Ty Fix.ops n → Prop),
      (∀ i, (∃ j, Γ i = tvar j) ∨ N (var i) (Γ i)) →
      (∀ {f B C} x, N f (arr B C) → N (app f x) C) →
      (∀ {f C} B, N f (all C) → N (tapp f B) (parts.inst C B)) →
      Head Γ e A ∨ N e A := by
  intro t
  induction t
  rename_i rule ps sub
  rcases rule with ⟨r,eq⟩ | ⟨_,_,_,⟨rfl⟩⟩
  case inr => intro _ _ _ _; left; exact .inr (.inr (.inl rfl))
  cases r <;> obtain ⟨rfl⟩ := eq
  case varTy n m Γ i =>
    intro N vars _ _
    rcases vars i with ⟨j,eq⟩ | h
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i,j,rfl,eq⟩)))))
    · exact .inr h
  case lamTy => intro _ _ _ _; left; exact .inl ⟨_,_,rfl⟩
  case tabsTy => intro _ _ _ _; left; exact .inr (.inl ⟨_,rfl⟩)
  case appTy n m Γ f x B A =>
    have tf : parts.Has Γ f (arr B A) := ps (0 : Fin 2)
    have tx : parts.Has Γ x B := ps (1 : Fin 2)
    have ty := parts.appTy tf tx
    intro N vars apN tapN
    rcases sub (0 : Fin 2) N vars apN tapN with h | h
    case inr => exact .inr (apN x h)
    left; right; right; right; right; right
    rcases h with ⟨D,b,rfl⟩ | ⟨b,rfl⟩ | rfl | ⟨D,rfl⟩ | ⟨_,_,_,eq⟩ | ⟨d,td,u,v⟩
    · obtain ⟨tb,targ⟩ := parts.beta_inv compat.inv ty
      refine ⟨_,parts.subst_last compat.ren compat.sub tb targ,
        fun θ s => close_beta θ s D b x,.inr ?_⟩
      intro τ
      rw [run_app]
      change E (0,ap (Untyped.subst τ (Untyped.lam (erase b))) _) _
      unfold run
      rw [Untyped.subst_lam,erase_sub]
      have eq : erase ∘ snoc var x = snoc Untyped.var (erase x) := by
        funext i; cases i using Fin.lastCases <;> simp only [Function.comp_apply,snoc_last,snoc_castSucc] <;> rfl
      rw [eq,← Untyped.close_beta]; exact WithST.Local.beta _ _ _
    · obtain ⟨_,eq,_⟩ := parts.premises compat.inv tf (fun z => z)
      cases (Tree.node.inj eq).1
    · cases (Tree.node.inj (fix_inv tf)).1
    · have args := eq_of_heq (Tree.node.inj (tapp_fix_inv tf)).2
      cases congrFun args true; cases congrFun args false
      refine ⟨_,parts.appTy tx ty,?_,.inr ?_⟩
      · intro θ s
        unfold close
        rw [parts.subst_app,parts.subst_app,parts.subst_app,parts.subst_tapp]
        have eq : subst θ s Fix.fix = Fix.fix := by apply congrArg (Tree.node _); funext i; cases i
        rw [eq]; exact .root (.inr (.unfoldFix _ _))
      · intro τ
        rw [run_app,run_app,run_app]
        have eq : run τ (tapp Fix.fix A) = Fix.erased := WithST.sub_fix τ
        rw [eq]; exact .root (.inl (.embed (i := ()) (.inr (.unfoldFix _ _))))
    · cases (Tree.node.inj eq).1
    · refine ⟨_,parts.appTy td tx,?_,?_⟩
      · intro θ s; unfold close; rw [parts.subst_app,parts.subst_app]
        exact .under (D := WithFix.dyn) (i := ()) (.inl (.appC _)) (u θ s)
      · rcases v with ⟨lt,eq⟩ | step
        · left; refine ⟨lt,?_⟩; intro τ; rw [run_app,run_app,eq]
        · right; intro τ; rw [run_app,run_app]
          exact .under (D := WithST.dyn) (i := .eval) (WithST.Demand.functionFrame (run τ x)) (step τ)
  case tappTy n m Γ f B C =>
    have tf : parts.Has Γ f (all C) := ps (0 : Fin 1)
    intro N vars apN tapN
    rcases sub (0 : Fin 1) N vars apN tapN with h | h
    case inr => exact .inr (tapN B h)
    left
    rcases h with ⟨_,_,rfl⟩ | ⟨b,rfl⟩ | rfl | ⟨_,rfl⟩ | ⟨_,_,_,eq⟩ | ⟨d,td,u,v⟩
    · obtain ⟨_,eq,_⟩ := parts.premises compat.inv tf (fun z => z)
      cases (Tree.node.inj eq).1
    · obtain ⟨_,eq,tb⟩ := parts.premises compat.inv tf (fun z => z)
      cases congrFun (eq_of_heq (Tree.node.inj eq).2) ()
      right; right; right; right; right
      refine ⟨_,parts.inst_body compat.ren compat.sub tb B,
        fun θ s => close_typeBeta θ s b B,.inl ⟨?_,?_⟩⟩
      · rw [rank_sub tb]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)
      · intro τ; unfold run; rw [erase_sub]
        exact congrArg (Untyped.subst τ) (TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (erase b)).symm
    · exact .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
    · cases (Tree.node.inj (tapp_fix_inv tf)).1
    · cases (Tree.node.inj eq).1
    · right; right; right; right; right
      refine ⟨_,parts.tappTy td B,?_,?_⟩
      · intro θ s; unfold close; rw [parts.subst_tapp,parts.subst_tapp]
        exact .under (D := WithFix.dyn) (i := ()) (.inl (.tappC _)) (u θ s)
      · exact v.imp (fun p => ⟨Nat.succ_lt_succ p.1,p.2⟩) id

private abbrev α₀ : Ty Fix.ops 1 := tvar 0
private abbrev Open (e : Tm Fix.ops 1 1) := parts.Has (fun _ => α₀) e α₀

private theorem progressOpen {e} (t : Open e) :
    (∃ i, e = var i) ∨ ∃ d, Open d ∧ Move e d := by
  have h := openHead t (fun _ _ => False) (fun _ => .inl ⟨0,rfl⟩)
    (fun _ h => h) (fun _ h => h)
  rcases h.resolve_right id with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ |
      ⟨i,_,eq,_⟩ | move
  · obtain ⟨_,eq,_⟩ := parts.premises compat.inv t (fun z => z); cases (Tree.node.inj eq).1
  · obtain ⟨_,eq,_⟩ := parts.premises compat.inv t (fun z => z); cases (Tree.node.inj eq).1
  · cases (Tree.node.inj (fix_inv t)).1
  · cases (Tree.node.inj (tapp_fix_inv t)).1
  · exact .inl ⟨i,eq⟩
  · exact .inr move

def identity : T := tabs (lam α₀ (var 0))
private abbrev old := close (fun _ : Fin 1 => U) (fun _ : Fin 1 => identity)
private abbrev erased := run (n := 1) (fun _ : Fin 1 => op .unitVal)

private theorem oldFinal (i : Fin 1) : WithFix.dyn.Final () (old (var i)) :=
  val_iff.mpr (.inl (.inr ⟨_,rfl⟩))

private theorem forward {x : T} (c : Done x) :
    ∀ e, Open e → x = old e → WithST.Converges 0 (erased e) := by
  refine Dynamics.Converges.induct (D := WithFix.dyn) (i := ())
    (P := fun x => ∀ e, Open e → x = old e → WithST.Converges 0 (erased e))
    (fun s t => unique s t) stop ?_ c
  rintro _ _ ih e t rfl
  rcases progressOpen t with ⟨i,rfl⟩ | ⟨d,h,u,v⟩
  · exact ⟨_,.refl,WithST.Demand.value_final rfl⟩
  have c := ih (u _ _) .refl d h rfl
  rcases v with ⟨_,eq⟩ | step
  · unfold erased; rw [eq]; exact c
  obtain ⟨z,l,f⟩ := c
  exact ⟨z,.cons (step _) l,f⟩

private def Back (y : State) := ∀ e, Open e → y = (0,erased e) → Done (old e)

private theorem backward {y : State} (c : WithST.dyn.Converges .eval y) : Back y := by
  refine Dynamics.Converges.induct (D := WithST.dyn) (i := .eval) (P := Back) WithST.step_unique
    (fun v s => WithST.Demand.halt_of_ready (i := .eval) (WithST.Demand.final_value v) ⟨_,s⟩) ?_ c
  intro y _ next e t eq
  induction e using WellFounded.induction (measure (fun e : Tm Fix.ops 1 1 => rank e)).wf with
  | h e ih =>
    rcases progressOpen t with ⟨i,rfl⟩ | ⟨d,h,u,v⟩
    · exact ⟨_,.refl,oldFinal i⟩
    suffices Done (old d) by
      obtain ⟨z,l,f⟩ := this
      exact ⟨z,.cons (u _ _) l,f⟩
    rcases v with ⟨lt,same⟩ | step
    · apply ih d lt h
      unfold erased at *
      rw [eq,same]
    · subst y; exact next (step _) .refl d h rfl

def observe {m} (e : Tm Fix.ops 0 m) :=
  app (tapp e U) (tabs (lam α₀ (var (Fin.last m))))

theorem observe_typed {Γ : Env Fix.ops 0 m} {e} (h : parts.Has Γ e U) :
    parts.Has Γ (observe e) U := by
  have f := parts.tappTy h U
  unfold U Parts.inst at f
  rw [parts.subst_arr] at f
  have a := parts.varTy (snoc (parts.weaken Γ) α₀) (Fin.last m)
  rw [snoc_last] at a
  exact parts.appTy f (parts.tabsTy (parts.lamTy a))

theorem observe_unit {q : T} (h : OK WithFix () q U) :
    Done (observe q) ↔ WithST.Converges 0 (ap (erase q) (op .unitVal)) := by
  let Γ : Env Fix.ops 1 1 := fun _ => α₀
  let w := subst (Fin.elim0 : Fin 0 → Ty Fix.ops 1) (Fin.elim0 : Fin 0 → Tm Fix.ops 1 1) q
  let e := app (tapp w α₀) (var 0)
  have hw := parts.subst_has compat.ren compat.sub h Γ Fin.elim0 Fin.elim0 (fun i => nomatch i)
  unfold U at hw
  rw [parts.subst_all,parts.subst_arr] at hw
  have f := parts.tappTy hw α₀
  unfold Parts.inst at f
  rw [parts.subst_arr] at f
  have t : Open e := parts.appTy f (parts.varTy Γ 0)
  have wo : old w = q := by
    unfold old close w subst
    rw [TwoLevel.subst_subst]
    refine Eq.trans ?_ (TwoLevel.subst_id _ q)
    congr 1
    exact Prod.ext (funext fun _ => funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
  have eo : old e = observe q := by
    unfold e old close
    rw [parts.subst_app,parts.subst_tapp]
    exact congrArg (fun z => app (tapp z U) identity) wo
  have we : erased w = erase q := by
    unfold erased run w
    rw [erase_closed,WithST.sub_lift,WithST.lift_zero]
  have ee : erased e = ap (erase q) (op .unitVal) := by
    unfold e erased
    rw [run_app,← we]; rfl
  rw [← eo,← ee]
  exact ⟨fun c => forward c e t rfl,fun c => backward c e t rfl⟩

private theorem close_observe {C : Tm Fix.ops 0 1} {A} {e : T}
    (c : parts.Has (fun _ => A) C U) (t : OK WithFix () e A) :
    Done (subst tvar (fun _ => e) (observe C)) ↔
      WithST.Converges 0 (ap (Untyped.subst (fun _ => erase e) (erase C)) (op .unitVal)) := by
  have ty := parts.subst_has compat.ren compat.sub c Fin.elim0 tvar (fun _ => e)
    (fun _ => by rw [parts.subst_id]; exact t)
  rw [parts.subst_id] at ty
  have eq : subst tvar (fun _ => e) (observe C) = observe (subst tvar (fun _ => e) C) := by
    unfold observe
    rw [parts.subst_app,parts.subst_tapp,parts.subst_id,parts.subst_tabs,parts.subst_lam]
    rfl
  rw [eq,observe_unit ty,erase_sub]; rfl

/-- Observing the result of an old context with `@U id` lets us compare results after passing `()`
following erasure. -/
theorem observe_context {C : Tm Fix.ops 0 1} {A e f}
    (c : parts.Has (fun _ => A) C U) (t : OK WithFix () e A) (u : OK WithFix () f A)
    (h : Contextual A e f) :
    WithST.Converges 0 (ap (Untyped.subst (fun _ => erase e) (erase C)) (op .unitVal)) ↔
    WithST.Converges 0 (ap (Untyped.subst (fun _ => erase f) (erase C)) (op .unitVal)) :=
  (close_observe c t).symm.trans ((h _ (observe_typed c)).trans (close_observe c u))

end Languages.SystemF.WithFix
