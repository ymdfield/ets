import Languages.SystemF.Backtranslation.Eval.Inspect

/-! Induction on ordinary evaluation. Decrease term size when merely descending to an evaluation
position, and the requested step count when both sides take at least one step. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "E" => WithFix.erase
variable {I : Type} {A : Locations I} {P Q : Family I 0} {x y e f : Expr} {n k : Nat}

private theorem match_unit (ih : Evaluates k) (known : Known A n) (safe : Safe .eval (n,caseUnit e x))
    (p : Layout A (op .caseUnit ◃ e) P) (q : Layout A x Q)
    (sm : Smaller (k+1) (Demand.size (caseUnit e x))) :
    Match (k+1) A n (caseUnit e x) (applied P Q) := by
  obtain ⟨_,_,b,l,rfl⟩ := p.unapp
  obtain ⟨ok,rfl⟩ := b.unop
  rw [lift_zero]
  let F : Demand.Frame .eval .eval := .inr (.unitScrutinee x)
  rcases sm known (@Safe.inside .eval .eval (n,e) F safe) l
    (by unfold caseUnit; simp only [Demand.size_app]; omega) with ⟨d,t⟩ | ⟨m,v,le,s,b,h⟩
  · refine .inl ⟨d.under F,?_⟩
    rintro a _ ⟨_,z,⟨_,y,rfl,u,rfl⟩,_,rfl⟩
    exact ((t u).arg z).before (unit_case y z).steps
  obtain rfl := Safe.unit (safe.after (s.under F)) b
  refine Match.next ih known safe le (Plus.before (s.under F)
    ⟨_,.root (.inr (.unitCase m x)),.refl⟩) (q.mono Retired.extend) ?_
  rintro a _ ⟨_,z,⟨_,y,rfl,u,rfl⟩,w,rfl⟩
  exact ⟨z,(unit_case y z).after ((arg (h.unit u) z).trans (unit_action z)),w⟩

private theorem match_bool (ih : Evaluates k) (known : Known A n) (safe : Safe .eval (n,caseBool e x y))
    (p : Layout A (op .caseBool ◃ e ◃ x) P) (q : Layout A y Q)
    (sm : Smaller (k+1) (Demand.size (caseBool e x y))) :
    Match (k+1) A n (caseBool e x y) (applied P Q) := by
  obtain ⟨_,_,g,t,rfl⟩ := p.unapp
  obtain ⟨_,_,b,l,rfl⟩ := g.unapp
  obtain ⟨ok,rfl⟩ := b.unop
  rw [lift_zero]
  let F : Demand.Frame .eval .eval := .inr (.boolScrutinee x y)
  rcases sm known (@Safe.inside .eval .eval (n,e) F safe) l
    (by unfold caseBool; simp only [Demand.size_app]; omega) with ⟨d,u⟩ | ⟨m,v,le,s,b,h⟩
  · refine .inl ⟨d.under F,?_⟩
    rintro a _ ⟨_,z,⟨_,w,⟨_,y,rfl,v,rfl⟩,_,rfl⟩,_,rfl⟩
    exact (((u v).arg w).arg z).before (bool_case y w z).steps
  obtain ⟨c,rfl⟩ := Safe.bool (safe.after (s.under F)) b
  have step : Plus .eval (n,caseBool e x y) (m,if c then x else y) :=
    Plus.before (s.under F) ⟨_,.root (.inr (.boolCase m c x y)),.refl⟩
  cases c
  · refine Match.next ih known safe le step (q.mono Retired.extend) ?_
    rintro a _ ⟨_,z,⟨_,w,⟨_,y,rfl,v,rfl⟩,_,rfl⟩,u,rfl⟩
    exact ⟨z,(bool_case y w z).after (h.choice v w z),u⟩
  · refine Match.next ih known safe le step (t.mono Retired.extend) ?_
    rintro a _ ⟨_,z,⟨_,w,⟨_,y,rfl,v,rfl⟩,u,rfl⟩,_,rfl⟩
    exact ⟨w,(bool_case y w z).after (h.choice v w z),u⟩

private theorem up (t : Layout A x P) :
    ∃ R, Layout A (lift 1 x) R ∧ ∀ {a z}, P a z → R a (lift 1 z) := by
  obtain ⟨_,l,e⟩ := t.substitute (σ := (Fin.elim0 : Fin 0 → Term 1))
    (T := fun _ _ => True) (fun i => nomatch i)
  exact ⟨_,l,fun h => e trivial h⟩

private theorem match_modify (ih : Evaluates k) (known : Known A n)
    (safe : Safe .eval (n,op .modifySTRef ◃ e ◃ x))
    (p : Layout A (op .modifySTRef ◃ e) P) (q : Layout A x Q) :
    Match (k+1) A n (op .modifySTRef ◃ e ◃ x) (applied P Q) := by
  obtain ⟨_,_,b,l,rfl⟩ := p.unapp
  obtain ⟨ok,rfl⟩ := b.unop
  rw [lift_zero]
  obtain ⟨_,a,u⟩ := up l
  obtain ⟨_,d,w⟩ := up q
  have t := Layout.app (.app (.prim .bind (by intro e; cases e))
    (.app (.prim .readSTRef (by intro e; cases e)) l))
    (.lam (.app (.app (.prim .writeSTRef (by intro e; cases e)) a) (.app d (.var 0))))
  refine Match.next ih known safe (Nat.le_refl _) ⟨_,.root (.inr (.modify n e x)),.refl⟩
    (t.mono Retired.extend) ?_
  rintro i _ ⟨_,z,⟨_,y,rfl,v,rfl⟩,h,rfl⟩
  exact ⟨_,modify_action y z,_,_,⟨_,_,(lift_zero _).symm,
    ⟨_,_,(lift_zero _).symm,v,rfl⟩,rfl⟩,⟨_,⟨_,_,⟨_,_,rfl,u v,rfl⟩,⟨_,_,w h,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

def Runs (k : Nat) := ∀ {I : Type} {A : Locations I} {n x P Q},
  Known A n → Safe .eval (n,op .runST ◃ x) → Layout A (op .runST) P → Layout A x Q →
    Match (k+1) A n (op .runST ◃ x) (applied P Q)

private theorem apply_call (ih : Evaluates k) (runs : Runs k)
    (known : Known A n) (safe : Safe .eval (n,f ◃ x)) (p : Layout A f P) (q : Layout A x Q)
    (sm : Smaller (k+1) (Demand.size (f ◃ x))) (call : Call f) :
    Match (k+1) A n (f ◃ x) (applied P Q) := by
  cases call with
  | enter => exact runs known safe p q
  | read => exact match_read known safe p q sm
  | write => exact match_write known safe p q sm
  | compare => exact match_compare known safe p q sm
  | unit => exact match_unit ih known safe p q sm
  | bool => exact match_bool ih known safe p q sm
  | modify => exact match_modify ih known safe p q
  | strict =>
    obtain ⟨_,_,l,_⟩ := p.unapp
    exact False.elim (l.unop.choose rfl)
  | fix =>
    cases p
    refine Match.next ih known safe (Nat.le_refl _)
      ⟨_,.root (.inl (.embed (i := ()) (.inr (.unfoldFix n x)))),.refl⟩
      ((q.app (.app .fix q)).mono Retired.extend) ?_
    rintro a _ ⟨_,z,rfl,v,rfl⟩
    exact ⟨_,⟨_,.root (.inl (.embed (i := ()) (.inr (.unfoldFix 0 z)))),.refl⟩,
      _,_,v,⟨_,_,rfl,v,rfl⟩,rfl⟩
  | beta b =>
    generalize eq : Untyped.lam b = v at p
    cases p with
    | @lam _ d _ t =>
      have same : b = d := congrFun (eq_of_heq (Tree.node.inj eq).2) ()
      subst d
      obtain ⟨_,l,g⟩ := t.beta_body q
      refine Match.next ih known safe (Nat.le_refl _) ⟨_,Local.beta n b x,.refl⟩
        (l.mono Retired.extend) ?_
      rintro a _ ⟨_,z,⟨d,u,rfl⟩,v,rfl⟩
      exact ⟨_,⟨_,Local.beta 0 d z,.refl⟩,g u v⟩
    | var i => exact Fin.elim0 i
    | _ => cases eq

private theorem no_get {r i} (h : Call (getRef (loc r i))) : False := by
  generalize e : getRef (loc r i) = z at h
  cases h <;> first | cases e | cases (Demand.Form.app.inj (congrArg Demand.form e)).1

private theorem no_put {r i} (h : Call (putBack r i x)) : False := by
  generalize e : putBack r i x = z at h
  cases h <;> first | cases e | cases congrArg Demand.form (Demand.Form.app.inj (congrArg Demand.form e)).1

private theorem eval_app (ih : Evaluates k) (runs : Runs k)
    (known : Known A n) (safe : Safe .eval (n,f ◃ x)) (p : Layout A f P) (q : Layout A x Q)
    (sm : Smaller (k+1) (Demand.size (f ◃ x))) (no : Demand.value (f ◃ x) = false) :
    Match (k+1) A n (f ◃ x) (applied P Q) := by
  cases vf : Demand.value f with
  | true => exact apply_call ih runs known safe p q sm (safe.call vf no)
  | false =>
    let F := Demand.functionFrame x
    rcases sm known (@Safe.inside .eval .eval (n,f) F safe) p
      (by rw [Demand.size_app]; omega) with ⟨l,t⟩ | ⟨m,v,le,s,b,h⟩
    · refine .inl ⟨l.under F,?_⟩
      rintro a _ ⟨y,z,u,_,rfl⟩; exact (t u).arg z
    have step := Plus.of_ne s (by intro e; cases e; exact Bool.noConfusion (vf.symm.trans b))
    have ok : Safe .eval (m,v ◃ x) := safe.after (s.under F)
    cases h with
    | plain t _ adv =>
      refine Match.next ih known safe le (step.under F) (.app t (q.mono Retired.extend)) ?_
      rintro a _ ⟨y,z,u,w,rfl⟩
      obtain ⟨_,l,e⟩ := adv vf u
      exact ⟨_,More.arg l z,_,_,e,w,rfl⟩
    | bool => cases ok.call b rfl
    | read => exact False.elim (no_get (ok.call b rfl))
    | write => exact False.elim (no_put (ok.call b rfl))

theorem ordinary (ih : Evaluates k) (runs : Runs k) : Evaluates (k+1) := by
  suffices ∀ d, Smaller (k+1) d from fun {_ _ _ x _} a s t =>
    this _ a s t (Nat.lt_succ_self (Demand.size x))
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ d sm =>
    intro I A n x P known safe t lt
    cases v : Demand.value x with
    | true =>
      exact .inr ⟨n,x,Nat.le_refl _,.refl,v,.plain (t.mono Retired.extend)
        (fun h => ⟨_,.refl,h⟩) (fun e => Bool.noConfusion (v.symm.trans e))⟩
    | false =>
      cases t with
      | app p q =>
        exact eval_app ih runs known safe p q
          (fun a s t l => sm a s t (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ lt))) v
      | var i => exact Fin.elim0 i
      | _ => contradiction

end Languages.SystemF.WithST.NoStrict.Replay
