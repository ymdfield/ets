import Languages.SystemF.Safety.Store

/-! Theorem 1, §4.4. Extract type annotations needed at evaluation positions from witnesses with
equal erasure. Since type arguments disappear, require the same proof for every instantiation
of a universally typed value. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST ST.Runtime ST.Erased
open Demand (value size size_app)

section
variable {n m p q : Nat} {Γ : Env WithST.ops n m} {δ : Fin m → Expr}
  {A B : Ty WithST.ops n} {e f x : Expr}

def Realizes (Γ : Env WithST.ops n m) (δ : Fin m → Expr) (e : Expr) (A : Ty WithST.ops n) :=
  ∃ t, Derives WithST.staticRules (.annotated (.has Γ t A)) ∧ Untyped.subst δ (erase t) = e

def Locations (Γ : Env WithST.ops n m) (δ : Fin m → Expr) :=
  ∃ name : Fin n → Nat, ∀ i, ∃ j A k, Γ i = stref (tvar j) A ∧ δ i = loc (name j) k

theorem Locations.atVar (h : Locations Γ δ) (i : Fin m) :
    (∃ s A, Γ i = stref s A) ∧ ∃ r j, δ i = loc r j := by
  obtain ⟨_,u⟩ := h
  obtain ⟨_,_,_,t,e⟩ := u i
  exact ⟨⟨_,_,t⟩,_,_,e⟩

def resolveEnv (δ : Fin m → Expr) (D : Scope) : Fin (m+D.cells) → Expr :=
  Fin.addCases δ (fun i => loc (D.name (D.address i).1) (D.address i).2)

theorem resolveEnv_eq (δ : Fin m → Expr) (D : Scope) (e : Term (m+D.cells)) :
    Untyped.subst δ (resolve D e) = Untyped.subst (resolveEnv δ D) e := by
  unfold resolve
  rw [Untyped.subst_subst]
  apply congrArg (fun σ => Untyped.subst σ e)
  funext i
  cases i using Fin.addCases <;>
    simp only [resolveEnv,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,subst_loc]
  rfl

theorem Locations.extend (h : Locations Γ δ) (D : Scope) (W : StoreTy WithST.ops n D) :
    Locations (extendStore Γ D W) (resolveEnv δ D) := by
  obtain ⟨name,h⟩ := h
  refine ⟨Fin.addCases name D.name,?_⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,A,k,eq,v⟩ := h i
    simp only [resolveEnv,extendStore,Fin.addCases_left,eq,ren_stref]
    exact ⟨j.castAdd _,_,k,rfl,by rw [Fin.addCases_left]; exact v⟩
  | right i =>
    simp only [resolveEnv,extendStore,Fin.addCases_right]
    exact ⟨_,_,_,rfl,by rw [Fin.addCases_right]⟩

theorem Realizes.rename {Ξ : Env WithST.ops p q} {ε : Fin q → Expr}
    (h : Realizes Γ δ e A) (a : Fin n → Fin p) (b : Fin m → Fin q)
    (ty : ∀ i, Ξ (b i) = renameTy a (Γ i)) (eq : ∀ i, ε (b i) = δ i) :
    Realizes Ξ ε e (renameTy a A) := by
  obtain ⟨t,u,rfl⟩ := h
  refine ⟨_,weaken a b ty u,?_⟩
  rw [erase_rename,Untyped.subst_rename,show ε ∘ b = δ from funext eq]

theorem Realizes.extend (h : Realizes Γ δ e A) (D : Scope) (W : StoreTy WithST.ops n D) :
    Realizes (extendStore Γ D W) (resolveEnv δ D) e (renameTy (Fin.castAdd D.regions) A) :=
  h.rename _ (Fin.castAdd D.cells) (fun i => by rw [extendStore,Fin.addCases_left])
    (fun i => by rw [resolveEnv,Fin.addCases_left])

theorem Realizes.hide {D : Scope} {W : StoreTy WithST.ops n D}
    (h : Realizes (extendStore Γ D W) (resolveEnv δ D) e (renameTy (Fin.castAdd D.regions) A)) :
    Realizes Γ δ e A := by
  obtain ⟨t,u,rfl⟩ := h
  refine ⟨Runtime.hide D t,?_,resolveEnv_eq δ D (erase t)⟩
  refine .apply (.inr (.inr (.inl ⟨_,.inr (.inr (.inr
    ⟨n,m,Γ,.inr (.inr (.inl ⟨D,A,.inl ⟨W,t,⟨rfl⟩⟩⟩))⟩)),rfl⟩))) ?_
  intro j; change Fin 1 at j; rw [Subsingleton.elim j 0]; exact u

theorem Realizes.app (g : Realizes Γ δ f (arr A B)) (u : Realizes Γ δ x A) :
    Realizes Γ δ (Untyped.app f x) B := by
  obtain ⟨t,ht,rfl⟩ := g
  obtain ⟨s,hs,rfl⟩ := u
  exact ⟨_,annotated_iff.mpr (typingParts.appTy (annotated_iff.mp ht) (annotated_iff.mp hs)),
    subst_app δ (erase t) (erase s)⟩

theorem Realizes.tapp {C} (g : Realizes Γ δ f (all C)) (U : Ty WithST.ops n) :
    Realizes Γ δ f (typingParts.inst C U) := by
  obtain ⟨t,ht,rfl⟩ := g
  exact ⟨_,annotated_iff.mpr (typingParts.tappTy (annotated_iff.mp ht) U),rfl⟩

/-- Observe root rules. Check locations against the active heap for reads and writes and check the
two regions against each other for comparisons. -/
def access : ∀ i : Mode, Config i → Config i → Bool → Bool
  | .exec r, (_,h,e), _, ok =>
    match Demand.form e with
    | .app f x =>
      match Demand.form f with
      | .get => match Demand.form x with
        | .location t j => ok && decide (t = r ∧ j < h.1)
        | _ => ok
      | .app g a => match Demand.form g, Demand.form a with
        | .set, .location t j => ok && decide (t = r ∧ j < h.1)
        | _, _ => ok
      | _ => ok
    | _ => ok
  | .eval, (_,e), _, ok =>
    match Demand.form e with
    | .app f y => match Demand.form f with
      | .app g x => match Demand.form g, Demand.form x, Demand.form y with
        | .prim .eqSTRef, .location r _, .location s _ => ok && (r == s)
        | _, _, _ => ok
      | _ => ok
    | _ => ok
  | .start, _, _, ok => ok

abbrev SafeStep (i : Mode) (x y : Config i) := WithST.dyn.Tick access i x true y true

def Move (Γ : Env WithST.ops n m) (δ : Fin m → Expr) (next : Nat) (e : Expr) (A : Ty WithST.ops n) :=
  ∃ k y, SafeStep .eval (next,e) (k,y) ∧ Realizes Γ δ y A

def EvalBelow (limit : Nat) :=
  ∀ {n m} {Γ : Env WithST.ops n m} {δ : Fin m → Expr} {e A}, Locations Γ δ →
    Realizes Γ δ e A → size e < limit → value e = false → ∀ next, Move Γ δ next e A

end

local notation "ap" => Untyped.app

/-- Distinguish functions stopping at partial application from functions stepping with all
arguments supplied. Keep the outer type and erasure fixed even inside `hidden`. -/
inductive View : ∀ {n m}, Env WithST.ops n m → (Fin m → Expr) → Expr → Ty WithST.ops n → Prop where
  | poly {Γ : Env WithST.ops n m} {δ e C} :
      (∀ U, View Γ δ e (typingParts.inst C U)) → View Γ δ e (all C)
  | fn {Γ : Env WithST.ops n m} {δ f A B} :
      (∀ x, value (ap f x) = true) →
      (∀ x, Realizes Γ δ x A → View Γ δ (ap f x) B) → View Γ δ f (arr A B)
  | redex {Γ : Env WithST.ops n m} {δ f A B} :
      (∀ x, value (ap f x) = false) →
      (∀ x, Realizes Γ δ x A → EvalBelow (size (ap f x)) → ∀ next, Move Γ δ next (ap f x) B) →
      View Γ δ f (arr A B)
  | hidden {Γ : Env WithST.ops n m} {δ e A} (D : Scope) (W : StoreTy WithST.ops n D) :
      View (extendStore Γ D W) (resolveEnv δ D) e (renameTy (Fin.castAdd D.regions) A) → View Γ δ e A
  | unit {Γ : Env WithST.ops n m} {δ e} : View Γ δ e unitTy
  | bool {Γ : Env WithST.ops n m} {δ e} : View Γ δ e boolTy
  | ref {Γ : Env WithST.ops n m} {δ e s A} : View Γ δ e (stref s A)
  | pure {Γ : Env WithST.ops n m} {δ s A x} :
      Realizes Γ δ x A → View Γ δ (Erased.ret x) (st s A)
  | bind {Γ : Env WithST.ops n m} {δ s A B x f} :
      Realizes Γ δ x (st s A) → Realizes Γ δ f (arr A (st s B)) → View Γ δ (Erased.bindM x f) (st s B)
  | new {Γ : Env WithST.ops n m} {δ s A x} :
      Realizes Γ δ x A → View Γ δ (Erased.newSTRef x) (st s (stref s A))
  | get {Γ : Env WithST.ops n m} {δ s A x} :
      Realizes Γ δ x (stref s A) → View Γ δ (getRef x) (st s A)
  | set {Γ : Env WithST.ops n m} {δ s A x y} :
      Realizes Γ δ x (stref s A) → Realizes Γ δ y A → View Γ δ (setRef x y) (st s (stref s A))

variable {n m p q : Nat} {Γ : Env WithST.ops n m} {δ : Fin m → Expr}
  {A B : Ty WithST.ops n} {e f x : Expr}

theorem View.specialize {C} (h : View Γ δ e (all C)) (U : Ty WithST.ops n) :
    View Γ δ e (typingParts.inst C U) := by
  generalize eq : all C = T at h
  induction h <;> try cases eq
  case poly g _ =>
    cases congrFun (eq_of_heq (Tree.node.inj eq).2) ()
    exact g U
  case hidden D W _ ih =>
    apply View.hidden D W
    rw [typingParts.rename_inst]
    exact ih _ (typingParts.rename_all _ _).symm

theorem View.apply (h : View Γ δ f (arr A B)) (u : Realizes Γ δ x A) :
    (value (ap f x) = true ∧ View Γ δ (ap f x) B) ∨
      (value (ap f x) = false ∧ (EvalBelow (size (ap f x)) → ∀ next, Move Γ δ next (ap f x) B)) := by
  generalize eq : arr A B = T at h
  induction h <;> try cases eq
  case fn yes g _ =>
    have args := eq_of_heq (Tree.node.inj eq).2
    cases congrFun args true; cases congrFun args false
    exact .inl ⟨yes x,g x u⟩
  case redex no g =>
    have args := eq_of_heq (Tree.node.inj eq).2
    cases congrFun args true; cases congrFun args false
    exact .inr ⟨no x,g x u⟩
  case hidden D W _ ih =>
    rcases ih (u.extend D W) (typingParts.rename_arr _ _ _).symm with v | ⟨no,g⟩
    · exact .inl ⟨v.1,.hidden D W v.2⟩
    · refine .inr ⟨no,fun smaller next => ?_⟩
      obtain ⟨k,y,s,t⟩ := g smaller next
      exact ⟨k,y,s,t.hide⟩

theorem Realizes.specialize {C : Ty WithST.ops (p+1)} {σ : Fin p → Ty WithST.ops n}
    (h : Realizes Γ δ e (substTy σ (all C))) (U : Ty WithST.ops n) :
    Realizes Γ δ e (substTy (snoc σ U) C) := by
  obtain ⟨t,u,rfl⟩ := h
  exact ⟨_,annotated_iff.mpr (typingParts.specialize (annotated_iff.mp u) U),rfl⟩

theorem Realizes.prim (Γ : Env WithST.ops n m) (δ : Fin m → Expr) (b : Prim) :
    Realizes Γ δ (Erased.op b) (substTy (fun i => tvar (Fin.elim0 i)) (scheme b)) :=
  ⟨_,annotated_iff.mpr (primitive Γ b),subst_op δ b⟩

theorem Move.frame {next} (h : Move Γ δ next x A) (F : Expr → Expr) (fr : Erased.Frame .eval .eval)
    (eq : ∀ n y, Erased.fill fr (n,y) = (n,F y))
    (build : ∀ {y}, Realizes Γ δ y A → Realizes Γ δ (F y) B) : Move Γ δ next (F x) B := by
  obtain ⟨k,y,s,t⟩ := h
  refine ⟨k,F y,?_,build t⟩
  rw [← eq,← eq]
  exact .under (D := WithST.dyn) (i := .eval) (j := .eval) (.inr fr) s

theorem Move.of_step {next k} {y : Tm WithST.ops n m}
    (h : WithST.dyn.Step .eval (next,x) (k,Untyped.subst δ (erase y)) ∧
      Derives WithST.staticRules (.annotated (.has Γ y A)))
    (stop : ∀ p, Demand.focus .eval (next,x) = some p → Demand.ready p.mode p.arg = true)
    (safe : access .eval (next,x) (k,Untyped.subst δ (erase y)) true = true := by rfl) :
    Move Γ δ next x A := by
  have t := Dynamics.Tick.root (D := WithST.dyn) (record := access) (a := true)
    (Demand.root_of_step h.1 stop)
  rw [safe] at t
  exact ⟨k,_,t,y,h.2,rfl⟩

private theorem View.quantify {σ : Fin p → Ty WithST.ops n} {C : Ty WithST.ops (p+1)}
    (h : ∀ U, View Γ δ e (substTy (snoc σ U) C)) : View Γ δ e (substTy σ (all C)) := by
  rw [typingParts.subst_all]
  exact .poly fun U => by rw [typingParts.inst_lift]; exact h U

private theorem sub_bool (σ : Fin p → Ty WithST.ops n) : substTy σ boolTy = boolTy := by
  apply congrArg (Tree.node _); funext j; cases j

private theorem view_modify (strict : Bool) (s A : Ty WithST.ops n) :
    View Γ δ (Erased.op (if strict then .modifySTRef' else .modifySTRef))
      (arr (stref s A) (arr (arr A A) (st s unitTy))) := by
  refine .fn (by cases strict <;> intros <;> rfl) fun r tr =>
    .redex (by cases strict <;> intros <;> rfl) fun f tf _ next => ?_
  obtain ⟨a,t,rfl⟩ := tr
  obtain ⟨b,u,rfl⟩ := tf
  have h := modify_step next δ strict t u
  cases strict <;>
    simp only [Bool.false_eq_true,↓reduceIte,ST.modifySTRef,ST.modifySTRef',op2,
      erase_app,erase_tapp,erase_op,subst_app,subst_op] at h <;>
      exact Move.of_step h (fun _ eq => nomatch eq)

theorem primitive_view (refs : Locations Γ δ) (b : Prim) (σ : Fin 0 → Ty WithST.ops n) :
    View Γ δ (Erased.op b) (substTy σ (scheme b)) := by
  cases b <;> rw [scheme]
  case unitVal => rw [sub_unit]; exact .unit
  case boolVal => rw [sub_bool]; exact .bool
  all_goals
    repeat (apply View.quantify; intro)
    simp only [typingParts.subst_arr,sub_st,sub_stref,sub_unit,sub_bool]
  case pure => exact .fn (fun _ => rfl) fun _ t => .pure t
  case newSTRef => exact .fn (fun _ => rfl) fun _ t => .new t
  case bind => exact .fn (fun _ => rfl) fun _ t => .fn (fun _ => rfl) fun _ u => .bind t u
  case modifySTRef => exact view_modify false _ _
  case modifySTRef' => exact view_modify true _ _
  case runST =>
    rename_i A
    rw [typingParts.subst_all,sub_st]
    refine .redex (fun _ => rfl) fun x tx _ next => ?_
    obtain ⟨p,t,rfl⟩ := tx
    have ts : substTy (typingParts.liftSub (snoc σ A)) (tvar 1) = tvar (Fin.last n) := rfl
    have ta : substTy (typingParts.liftSub (snoc σ A)) (tvar 0) = renameTy Fin.castSucc A := rfl
    rw [ts,ta] at t
    have h := run_start Γ next δ A p t
    simp only [ST.runST,erase_app,erase_tapp,erase_op,subst_app,subst_op] at h
    exact Move.of_step h (fun _ eq => nomatch eq)
  case caseUnit =>
    rename_i A
    refine .fn (fun _ => rfl) fun e te => .redex (fun _ => rfl) fun x tx ih next => ?_
    cases v : value e with
    | false =>
      have u := Realizes.prim Γ δ .caseUnit
      rw [scheme] at u
      have g := u.specialize A
      rw [typingParts.subst_arr,typingParts.subst_arr,sub_unit] at g
      exact (ih refs te (by simp only [size_app]; omega) v next).frame
        (fun z => Erased.caseUnit z x) (.unitScrutinee x) (fun _ _ => rfl) (fun tz => (g.app tz).app tx)
    | true =>
      obtain ⟨t,u,rfl⟩ := te
      rw [canonical_unit refs.atVar v u]
      exact ⟨_,_,.root (.inr (.unitCase next x)),tx⟩
  case caseBool =>
    rename_i A
    refine .fn (fun _ => rfl) fun e te => .fn (fun _ => rfl) fun x tx =>
      .redex (fun _ => rfl) fun y ty ih next => ?_
    cases v : value e with
    | false =>
      have u := Realizes.prim Γ δ .caseBool
      rw [scheme] at u
      have g := u.specialize A
      simp only [typingParts.subst_arr,sub_bool] at g
      exact (ih refs te (by simp only [size_app]; omega) v next).frame
        (fun z => Erased.caseBool z x y) (.boolScrutinee x y) (fun _ _ => rfl)
        (fun tz => ((g.app tz).app tx).app ty)
    | true =>
      obtain ⟨t,u,rfl⟩ := te
      obtain ⟨b,eq⟩ := canonical_bool refs.atVar v u
      rw [eq]
      refine ⟨_,_,.root (.inr (.boolCase next b x y)),?_⟩
      cases b
      · exact ty
      · exact tx
  case readSTRef =>
    rename_i s A
    refine .redex (fun _ => rfl) fun x tx ih next => ?_
    cases v : value x with
    | false =>
      have u := Realizes.prim Γ δ .readSTRef
      rw [scheme] at u
      have g := (u.specialize s).specialize A
      rw [typingParts.subst_arr,sub_stref,sub_st] at g
      exact (ih refs tx (by rw [size_app]; omega) v next).frame Erased.readSTRef .matchRead
        (fun _ _ => rfl) (fun tz => g.app tz)
    | true =>
      obtain ⟨t,u,rfl⟩ := tx
      obtain ⟨_,_,eq⟩ := canonical_ref refs.atVar v u
      simpa only [ST.readSTRef,op2,erase_app,erase_tapp,erase_op,subst_app,subst_op] using
        Move.of_step (read_step next δ u eq) (by
          simp only [ST.readSTRef,op2,erase_app,erase_tapp,erase_op,subst_app,subst_op,eq]
          intro p hp; cases hp; rfl)
  case writeSTRef =>
    rename_i s A
    refine .fn (fun _ => rfl) fun x tx => .redex (fun _ => rfl) fun y ty ih next => ?_
    cases v : value x with
    | false =>
      have u := Realizes.prim Γ δ .writeSTRef
      rw [scheme] at u
      have g := (u.specialize s).specialize A
      simp only [typingParts.subst_arr,sub_stref,sub_st,sub_unit] at g
      exact (ih refs tx (by simp only [size_app]; omega) v next).frame
        (fun z => Erased.writeSTRef z y) (.matchWrite y) (fun _ _ => rfl)
        (fun tz => (g.app tz).app ty)
    | true =>
      obtain ⟨t,u,rfl⟩ := tx
      obtain ⟨_,_,eq⟩ := canonical_ref refs.atVar v u
      obtain ⟨a,b,rfl⟩ := ty
      have h := write_step next δ u eq b
      simp only [ST.writeSTRef,op2,erase_app,erase_tapp,erase_op,subst_app,subst_op] at h
      exact Move.of_step h (by rw [eq]; intro p hp; cases hp; rfl)
  case eqSTRef =>
    rename_i s A
    refine .fn (fun _ => rfl) fun x tx => .redex (fun _ => rfl) fun y ty ih next => ?_
    have u := Realizes.prim Γ δ .eqSTRef
    rw [scheme] at u
    have g := (u.specialize s).specialize A
    simp only [typingParts.subst_arr,sub_stref,sub_bool] at g
    cases v : value x with
    | false =>
      exact (ih refs tx (by simp only [size_app]; omega) v next).frame
        (fun z => Erased.eqSTRef z y) (.eqLeft y) (fun _ _ => rfl) (fun tz => (g.app tz).app ty)
    | true =>
      obtain ⟨a,b,rfl⟩ := tx
      obtain ⟨r,i,eq⟩ := canonical_ref refs.atVar v b
      cases w : value y with
      | false =>
        rw [eq] at ih ⊢
        have l : Realizes Γ δ (loc r i) (stref s A) := ⟨a,b,eq⟩
        exact (ih refs ty (by rw [size_app]; omega) w next).frame
          (Erased.eqSTRef (loc r i)) (.eqRight r i) (fun _ _ => rfl) (fun tz => (g.app l).app tz)
      | true =>
        obtain ⟨c,d,rfl⟩ := ty
        obtain ⟨t,j,eq'⟩ := canonical_ref refs.atVar w d
        obtain ⟨name,hname⟩ := refs
        obtain ⟨i₁,rfl,rfl⟩ := canonical_region name hname b eq
        obtain ⟨i₂,same,rfl⟩ := canonical_region name hname d eq'
        obtain rfl : i₁ = i₂ := eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Tree.node.inj same).1)).2
        have h := compare_step next δ Γ (tvar i₁) A eq eq'
        simp only [ST.eqSTRef,op2,erase_app,erase_tapp,erase_op,subst_app,subst_op] at h
        exact Move.of_step h (by rw [eq,eq']; intro p hp; cases hp; rfl) (by
          rw [eq,eq']; change (true && (name i₁ == name i₁)) = true; simp)

theorem realize_subst {Ξ : Env WithST.ops p m} {t} (δ : Fin m → Expr) (σ : Fin n → Ty WithST.ops p)
    (lookup : ∀ i, Ξ i = substTy σ (Γ i)) (h : typingParts.Has Γ t A) :
    Realizes Ξ δ (Untyped.subst δ (erase t)) (substTy σ A) := by
  refine ⟨_,substitute σ var ?_ (annotated_iff.mpr h),congrArg (Untyped.subst δ) (erase_subst_types σ t)⟩
  intro i
  rw [← lookup]
  exact annotated_iff.mpr (typingParts.varTy Ξ i)

private def Expose (Γ : Env WithST.ops n m) (t : Tm WithST.ops n m) (A : Ty WithST.ops n) :=
  ∀ (p) (Ξ : Env WithST.ops p m) (δ : Fin m → Expr) (σ : Fin n → Ty WithST.ops p),
    (∀ i, Ξ i = substTy σ (Γ i)) → Locations Ξ δ → value (Untyped.subst δ (erase t)) = true →
    View Ξ δ (Untyped.subst δ (erase t)) (substTy σ A)

private theorem expose {t} (h : typingParts.Has Γ t A) : Expose Γ t A := by
  refine IC.Cases.derive (P := fun j => match j with | .has Δ x T => Expose Δ x T)
    (IC.Cases.sum ?_ ?_) h
  · rintro _ ⟨r,eq⟩ ps ih
    cases r <;> obtain ⟨rfl⟩ := eq <;> intro p Ξ δ σ lookup refs v
    case varTy i =>
      obtain ⟨⟨s,A,eq⟩,_⟩ := refs.atVar i
      rw [← lookup,eq]; exact .ref
    case lamTy n m Γ A b B =>
      rw [typingParts.subst_arr]
      refine .redex (fun _ => rfl) fun x tx _ next => ?_
      obtain ⟨a,u,rfl⟩ := tx
      have l := typingParts.lamTy (Γ := Γ) (A := A) (b := b) (B := B) (ps (0 : Fin 1))
      have ht := substitute (Ξ := Ξ) σ var (fun i => by
        rw [← lookup]; exact annotated_iff.mpr (typingParts.varTy Ξ i)) (annotated_iff.mpr l)
      rw [typingParts.subst_arr] at ht
      have appTy := annotated_iff.mpr (typingParts.appTy (annotated_iff.mp ht) (annotated_iff.mp u))
      rw [typingParts.subst_lam] at appTy
      have step := Move.of_step (beta_preservation Ξ next δ appTy) (fun _ eq => nomatch eq)
      rw [erase_app,subst_app,← typingParts.subst_lam,erase_subst_types] at step
      exact step
    case appTy n m Γ f x A B =>
      rw [erase_app,subst_app] at v ⊢
      have vf : value (Untyped.subst δ (erase f)) = true := by
        cases eq : value (Untyped.subst δ (erase f)) with
        | true => rfl
        | false => exact Bool.noConfusion ((Demand.app_not_value eq _).symm.trans v)
      have g := ih (0 : Fin 2) p Ξ δ σ lookup refs vf
      erw [typingParts.subst_arr] at g
      rcases g.apply (realize_subst δ σ lookup (ps (1 : Fin 2))) with ⟨_,u⟩ | ⟨no,_⟩
      · exact u
      · exact Bool.noConfusion (no.symm.trans v)
    case tabsTy =>
      apply View.quantify
      intro U
      refine ih (0 : Fin 1) p Ξ δ (snoc σ U) ?_ refs v
      intro i
      simp only [typingParts.subst_rename,snoc_castSucc,lookup]
    case tappTy =>
      have g := ih (0 : Fin 1) p Ξ δ σ lookup refs v
      erw [typingParts.subst_all] at g
      rw [typingParts.subst_inst]
      exact g.specialize _
  · rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,b,⟨rfl⟩⟩ | ⟨n,m,Γ,u⟩) _ ih
    · intro p Ξ δ σ _ _ _
      have eq (l) : Untyped.subst δ (erase (Fix.fix (E := WithST.ops) (n := l))) = Fix.erased := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]
      unfold Fix.scheme
      apply View.quantify
      intro A
      rw [typingParts.subst_arr,typingParts.subst_arr]
      have last : substTy (snoc σ A) (tvar (Fin.last n)) = A := snoc_last σ A
      rw [last]
      refine .redex (fun _ => rfl) fun x tx _ next => ?_
      obtain ⟨a,t,rfl⟩ := tx
      have step := Move.of_step (unfold_fix Ξ next δ A a t) (fun _ eq => nomatch eq)
      rw [erase_app,subst_app,erase_tapp,eq] at step
      exact step
    · intro p Ξ δ σ _ refs _
      rw [erase_op,subst_op,typingParts.subst_rename]
      exact primitive_view refs b _
    rcases u with eq | eq | ⟨D,T,(⟨W,x,eq⟩ | ⟨r,k,W,h,x,eq⟩)⟩ | ⟨x,y,B,C,eq⟩
    all_goals obtain ⟨rfl⟩ := eq; intro p Ξ δ σ lookup refs v
    · rw [typingParts.subst_rename,scheme]
      apply View.quantify; intro
      apply View.quantify; intro
      rw [typingParts.subst_arr,sub_stref,sub_st]
      have eq : Untyped.subst δ (erase (Runtime.getST (E := WithST.ops) (n := n))) = Erased.getST := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]
      exact .fn (fun _ => rfl) fun _ t => .get t
    · rw [typingParts.subst_rename]
      unfold setScheme
      apply View.quantify; intro
      apply View.quantify; intro
      simp only [typingParts.subst_arr,sub_stref,sub_st]
      have eq : Untyped.subst δ (erase (Runtime.setST (E := WithST.ops) (n := n))) = Erased.setST := by
        apply congrArg (Tree.node _); funext j; cases j
      rw [eq]
      exact .fn (fun _ => rfl) fun _ t => .fn (fun _ => rfl) fun _ u => .set t u
    · let τ := underTypes D.regions σ
      let W' := substTy τ ∘ W
      change value (Untyped.subst δ (resolve D (erase x))) = true at v
      change View Ξ δ (Untyped.subst δ (resolve D (erase x))) _
      rw [resolveEnv_eq] at v ⊢
      apply View.hidden D W'
      rw [← sub_outer]
      refine ih (0 : Fin 1) _ _ _ τ ?_ (refs.extend D W') v
      intro i
      cases i using Fin.addCases <;>
        simp only [extendStore,Fin.addCases_left,Fin.addCases_right,lookup,τ,W',Function.comp_apply,
          sub_outer,sub_stref,sub_region]
    · exact Bool.noConfusion (show false = true from v)
    · exact Bool.noConfusion (show false = true from v)

theorem typed_value (refs : Locations Γ δ) (h : Realizes Γ δ e A) (v : value e = true) :
    View Γ δ e A := by
  obtain ⟨t,u,rfl⟩ := h
  rw [← typingParts.subst_id A]
  exact expose (annotated_iff.mp u) n Γ δ tvar (fun i => (typingParts.subst_id (Γ i)).symm) refs v

end Languages.SystemF.WithST
