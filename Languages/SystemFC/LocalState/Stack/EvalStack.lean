import Languages.SystemFC.LocalState.Stack.SpecializeScope

/-! Paper proof §5, Lemma 4. Fill the evaluation frame hole with `unitVal` to extract `plain` for
types, evidence and unevaluated subterms outside it. At a type abstraction extend the context
by one only if the evaluation position was originally outside the abstraction. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (unScope)
variable {g : WithPrelude source} {n u m r d : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {x y : Tm ops n 0 0} {A : Ty ops n} {γ : Co ops n 0}

abbrev EvalStack (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) :=
  Stacked g w (eval n 0 0 Γ)
abbrev ExecStack (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) (r : Nat) :=
  Stacked g w (exec n 0 0 Γ r)

theorem plainApp {x y : Tm ops n u m} : plain w d (app x y) ↔ plain w d x ∧ plain w d y :=
  ⟨fun p => ⟨plain_scope.mp (p true),plain_scope.mp (p false)⟩,
   fun ⟨h,k⟩ => by rintro (_|_); exact plain_scope.mpr k; exact plain_scope.mpr h⟩
theorem plainTapp {x : Tm ops n u m} : plain w d (tapp x A) ↔ plain w d x ∧ plain w d A :=
  ⟨fun p => ⟨plain_scope.mp (p true),plain_scope.mp (p false)⟩,
   fun ⟨h,k⟩ => by rintro (_|_); exact plain_scope.mpr k; exact plain_scope.mpr h⟩
theorem plainCapp {x : Tm ops n u m} {γ : Co ops n u} :
    plain w d (capp x γ) ↔ plain w d x ∧ plain w d γ :=
  ⟨fun p => ⟨plain_scope.mp (p true),plain_scope.mp (p false)⟩,
   fun ⟨h,k⟩ => by rintro (_|_); exact plain_scope.mpr k; exact plain_scope.mpr h⟩
theorem plainCast {x : Tm ops n u m} {γ : Co ops n u} :
    plain w d (castTm x γ) ↔ plain w d x ∧ plain w d γ :=
  ⟨fun p => ⟨plain_scope.mp (p true),plain_scope.mp (p false)⟩,
   fun ⟨h,k⟩ => by rintro (_|_); exact plain_scope.mpr k; exact plain_scope.mpr h⟩
theorem plainSeq {x y : Tm ops n u m} :
    plain w d (Runtime.seq x y) ↔ plain w d x ∧ plain w d y :=
  ⟨fun p => ⟨plain_scope.mp (p true),plain_scope.mp (p false)⟩,
   fun ⟨h,k⟩ => by rintro (_|_); exact plain_scope.mpr k; exact plain_scope.mpr h⟩

theorem evalTop (s : Stacked g w (.inl .top) x₀) : EvalStack g w .empty x₀ := by
  cases s with
  | focus p a => exact .focus p a
  | wrap f _ h =>
    rcases f with ⟨f|e⟩|f|e
    · cases f; exact h
    · cases e
    · cases f
    · cases e

local macro "invertStack " t:term " at " h:ident " with " eq:ident ppSpace
    p:ident ppSpace a:ident ppSpace ok:ident ppSpace s:ident : tactic => `(tactic| (
  generalize $eq : $t = term at *
  cases ($h)
  case' focus $p:ident $a:ident => subst term
  case' wrap $s:ident f $ok:ident =>
    rcases f with ⟨f|e⟩|f|e
    case' inl.inl => cases f
    case' inl.inr => cases e
    case' inr.inl => cases f
    case' inr.inr => cases e
  all_goals try cases ($eq)
  case' focus => skip))

local macro "binaryStack " eq:ident : tactic => `(tactic| (
  have cs := eq_of_heq (Tree.node.inj $eq).2
  cases unScope (congrFun cs true)
  cases unScope (congrFun cs false)))

theorem evalCast (h : EvalStack g w Γ (castTm x γ)) :
    EvalStack g w Γ x ∧ plain w n γ := by
  invertStack (castTm x γ) at h with eq p a ok s
  · obtain ⟨t,q⟩ := plainCast.mp p; exact ⟨.focus t a,q⟩
  · binaryStack eq
    exact ⟨s, (plainCast.mp (ok unitVal (fun i => nomatch i))).2⟩

theorem evalTapp (h : EvalStack g w Γ (tapp x A)) :
    EvalStack g w Γ x ∧ plain w n A := by
  invertStack (tapp x A) at h with eq p a ok s
  · obtain ⟨t,q⟩ := plainTapp.mp p; exact ⟨.focus t a,q⟩
  · binaryStack eq
    exact ⟨s,(plainTapp.mp (ok unitVal (fun i => nomatch i))).2⟩

theorem evalCapp (h : EvalStack g w Γ (capp x γ)) :
    EvalStack g w Γ x ∧ plain w n γ := by
  invertStack (capp x γ) at h with eq p a ok s
  · obtain ⟨t,q⟩ := plainCapp.mp p; exact ⟨.focus t a,q⟩
  · binaryStack eq
    exact ⟨s,(plainCapp.mp (ok unitVal (fun i => nomatch i))).2⟩

theorem evalSeq (h : EvalStack g w Γ (Runtime.seq x y)) :
    EvalStack g w Γ x ∧ plain w n y := by
  invertStack (Runtime.seq x y) at h with eq p a ok s
  · obtain ⟨t,q⟩ := plainSeq.mp p; exact ⟨.focus t a,q⟩
  · binaryStack eq
    exact ⟨s,(plainSeq.mp (ok unitVal (fun i => nomatch i))).2⟩

theorem evalTabs {k} {v : Tm ops (n+1) 0 0} (h : EvalStack g w Γ (tabs k v)) :
    EvalStack g w (Γ.ty k) v := by
  invertStack (tabs k v) at h with eq p a ok s
  · exact .focus (plain_mono (Nat.le_succ _) (plain_scope.mp (p ()))) (Scoped.ty a k)
  all_goals
    cases (Tree.node.inj eq).1
    cases unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) ())
    assumption

theorem evalCases {z} {ks : Alternatives z} {b c d : Fin z → Nat}
    {rhs : ∀ i, Tm ops (n+b i) (0+c i) (0+d i)}
    (h : EvalStack g w Γ (cases ks b c d A x rhs)) :
    EvalStack g w Γ x ∧ plain w n A ∧ ∀ i, plain w n (rhs i) := by
  invertStack (cases ks b c d A x rhs) at h with eq p a ok s
  · exact ⟨.focus (plain_scope.mp (p (.inl false))) a,plain_scope.mp (p (.inl true)),
      fun i => plain_scope.mp (p (.inr i))⟩
  · cases (Tree.node.inj eq).1
    have cs := eq_of_heq (Tree.node.inj eq).2
    cases unScope (congrFun cs (.inl false))
    cases unScope (congrFun cs (.inl true))
    cases funext (fun i => unScope (congrFun cs (.inr i)))
    have p := ok unitVal (fun i => nomatch i)
    exact ⟨s,plain_scope.mp (p (.inl true)),fun i => plain_scope.mp (p (.inr i))⟩

theorem evalRun {z : State ops n 0 0} (h : EvalStack g w Γ (closeRun r z)) :
    ExecStack g w Γ r z := by
  rcases z with ⟨⟨l,ts,xs⟩,e⟩
  invertStack (closeRun r (⟨l,ts,xs⟩,e)) at h with eq p a ok s
  case focus => exact False.elim p
  all_goals
    cases (Tree.node.inj eq).1
    have cs := eq_of_heq (Tree.node.inj eq).2
    cases funext (fun i => unScope (congrFun cs (.inl i)))
    cases funext (fun i => unScope (congrFun cs (.inr (.inl i))))
    cases unScope (congrFun cs (.inr (.inr ())))
    assumption

theorem evalApp (h : EvalStack g w Γ (app x y)) :
    (EvalStack g w Γ x ∧ plain w n y) ∨
    (∃ s B, x = op2 .readSTRef s B ∧ plain w n x ∧ EvalStack g w Γ y) ∨
    (∃ s B z, x = app (op2 .writeSTRef s B) z ∧
      plain w n (op2 (u := 0) (m := 0) .writeSTRef s B) ∧ EvalStack g w Γ z ∧ plain w n y) ∨
    (∃ s B z, x = app (op2 .eqSTRef s B) z ∧
      plain w n (op2 (u := 0) (m := 0) .eqSTRef s B) ∧ EvalStack g w Γ z ∧ plain w n y) ∨
    (∃ s B z, x = app (op2 .eqSTRef s B) z ∧ (∃ t i C, Matches (loc t i C) z) ∧
      plain w n x ∧ EvalStack g w Γ y) := by
  invertStack (app x y) at h with eq p a ok s
  case focus =>
    obtain ⟨p,q⟩ := plainApp.mp p
    exact .inl ⟨.focus p a,q⟩
  all_goals
    have cs := eq_of_heq (Tree.node.inj eq).2
    have e := unScope (congrFun cs true)
    have t := unScope (congrFun cs false)
    subst x y
    obtain ⟨l,u⟩ := plainApp.mp (ok unitVal (fun i => nomatch i))
  case sAppCong => exact .inl ⟨s,u⟩
  case matchRead => exact .inr (.inl ⟨_,_,rfl,l,s⟩)
  case matchWrite => exact .inr (.inr (.inl ⟨_,_,_,rfl,(plainApp.mp l).1,s,u⟩))
  case eqLeft => exact .inr (.inr (.inr (.inl ⟨_,_,_,rfl,(plainApp.mp l).1,s,u⟩)))
  case eqRight => exact .inr (.inr (.inr (.inr ⟨_,_,_,rfl,by assumption,l,s⟩)))

theorem evalLam {t : Tm ops n 0 1} (h : EvalStack g w Γ (lam A t)) :
    Scoped g w Γ ∧ plain w n (lam A t) := by
  invertStack (lam A t) at h with eq p a ok s
  exact ⟨a,p⟩

theorem evalCabs {k role B} {t : Tm ops n 1 0} (h : EvalStack g w Γ (cabs k role A B t)) :
    Scoped g w Γ ∧ plain w n (cabs k role A B t) := by
  invertStack (cabs k role A B t) at h with eq p a ok s
  exact ⟨a,p⟩

theorem evalData {i} (h : EvalStack g w Γ (dataCon i)) : Scoped g w Γ := by
  invertStack (dataCon (E := ops) (n := n) (u := 0) (m := 0) i) at h with eq p a ok s
  exact a

theorem evalOp {prim} (h : EvalStack g w Γ (ST.op prim)) : Scoped g w Γ := by
  invertStack (ST.op (E := ops) (n := n) (u := 0) (m := 0) prim) at h with eq p a ok s
  exact a

theorem evalLoc {t i} (h : EvalStack g w Γ (loc t i A)) :
    Scoped g w Γ ∧ plain w n (loc (u := 0) (m := 0) t i A) := by
  invertStack (loc (u := 0) (m := 0) t i A) at h with eq p a ok s
  exact ⟨a,p⟩

theorem evalGet {t} (h : EvalStack g w Γ (getST t A x)) :
    Scoped g w Γ ∧ plain w n (getST t A x) := by
  invertStack (getST t A x) at h with eq p a ok s
  exact ⟨a,p⟩

theorem evalSet {t} (h : EvalStack g w Γ (setST t A x y)) :
    Scoped g w Γ ∧ plain w n (setST t A x y) := by
  invertStack (setST t A x y) at h with eq p a ok s
  exact ⟨a,p⟩

end Languages.SystemFC.WithST
