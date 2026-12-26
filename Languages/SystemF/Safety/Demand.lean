import Languages.SystemF.Composition
import Languages.SystemF.API.ST.Instrumented

/-! Evaluation demands after erasure. Separate ordinary evaluation of function positions and
actions from application and execution respectively. Count only actual `WithST.dyn.Step` steps
in demand segment lengths. -/
namespace Languages.SystemF.WithST.Demand
open ETS ETS.Binding ST.Erased
local notation "ap" => Untyped.app

inductive Form where
  | app (f x : Expr)
  | prim (p : ST.Prim)
  | get | set | fix | lam
  | location (r i : Nat)
  | seq (x y : Expr)
  | run (r : Nat) (h : Heap 0) (e : Expr)

def form : Expr → Form
  | .node (.inl i) _ => Fin.elim0 i
  | .node (.inr (.inl .app)) c => .app (c true) (c false)
  | .node (.inr (.inl .lam)) _ => .lam
  | .node (.inr (.inr (.inl .fix))) _ => .fix
  | .node (.inr (.inr (.inr (.prim p)))) _ => .prim p
  | .node (.inr (.inr (.inr .getST))) _ => .get
  | .node (.inr (.inr (.inr .setST))) _ => .set
  | .node (.inr (.inr (.inr (.loc r i)))) _ => .location r i
  | .node (.inr (.inr (.inr .seq))) c => .seq (c true) (c false)
  | .node (.inr (.inr (.inr (.run r k)))) c => .run r ⟨k,fun i => c (some i)⟩ (c none)

def value (e : Expr) : Bool :=
  match form e with
  | .seq .. | .run .. => false
  | .app f _ =>
    match form f with
    | .prim .caseUnit | .prim .caseBool | .prim .bind | .prim .writeSTRef | .prim .modifySTRef
    | .prim .modifySTRef' | .prim .eqSTRef | .prim .pure | .prim .newSTRef | .get | .set => true
    | .app g _ => match form g with
      | .prim .caseBool | .prim .bind | .set => true
      | _ => false
    | _ => false
  | _ => true

def ready : ∀ i : Mode, Config i → Bool
  | .start, _ => false
  | .eval, (_,e) => value e
  | .exec _, (_,_,e) => match form e with
    | .app f _ => match form f with | .prim .pure => true | _ => false
    | _ => false

abbrev Step := WithST.dyn.Step
abbrev Final := WithST.dyn.Final

theorem final_value {n : Nat} {e : Expr} (h : Final .eval (n,e)) : value e = true := by
  cases h with
  | apply s _ =>
    rcases s with ⟨⟨⟨⟩,a⟩,⟨s,eq⟩⟩ | s
    · change (⟨Mode.eval,a⟩ : Sigma Config) = ⟨.eval,n,e⟩ at eq
      cases eq
      rcases s with s | s
      · obtain ⟨b,hb⟩ := s.down
        change e = Untyped.lam b at hb
        subst e
        rfl
      · have hb : e = Fix.erased := s.down
        subst e
        rfl
    · rcases s with ⟨_,⟨eq⟩⟩ | h
      · cases eq
      · change PLift (Value e) at h
        cases h.down <;> rfl

theorem source_form (e : Expr) : match form e with
    | .app f x => e = ap f x
    | .prim p => e = op p
    | .get => e = getST
    | .set => e = setST
    | .fix => e = Fix.erased
    | .lam => ∃ b, e = Untyped.lam b
    | .location r i => e = loc r i
    | _ => True := by
  cases e with
  | node a c =>
    rcases a with i | (a | (a | a))
    · exact Fin.elim0 i
    all_goals
      cases a <;> simp only [form] <;> first
        | trivial
        | (refine ⟨c (),?_⟩; rfl)
        | (apply congrArg (Tree.node _); funext p; cases p <;> rfl)

private theorem st_final {n e} (h : Value e) : Final .eval (n,e) :=
  .apply (.inr (.inr ⟨h⟩)) (fun p => nomatch p)

theorem value_final {n : Nat} {e : Expr} (h : value e = true) : Final .eval (n,e) := by
  have eq := source_form e
  unfold value at h
  cases he : form e <;> rw [he] at h eq <;> try contradiction
  case lam =>
    obtain ⟨b,rfl⟩ := eq
    exact .apply (.inl ⟨⟨(),(n,Untyped.lam b)⟩,⟨.inl ⟨⟨b,rfl⟩⟩,rfl⟩⟩) (fun p => nomatch p)
  case fix =>
    subst e
    exact .apply (.inl ⟨⟨(),(n,Fix.erased)⟩,⟨.inr ⟨rfl⟩,rfl⟩⟩) (fun p => nomatch p)
  case app f x =>
    subst e
    dsimp only at h
    have ef := source_form f
    cases hf : form f <;> rw [hf] at h ef <;> try contradiction
    case app g y =>
      subst f
      dsimp only at h
      have eg := source_form g
      cases hg : form g <;> rw [hg] at h eg <;> try contradiction
      case prim p => subst g; cases p <;> first | contradiction | (apply st_final; constructor)
      all_goals subst g; apply st_final; constructor
    case prim p => subst f; cases p <;> first | contradiction | (apply st_final; constructor)
    all_goals subst f; apply st_final; constructor
  all_goals subst e; apply st_final; constructor

structure Part (i : Mode) where
  mode : Mode
  plug : Config mode → Config i
  arg : Config mode

variable {i j : Mode}

def part (f : ST.Erased.Frame i j) (x : Config i) : Part j := ⟨i,ST.Erased.fill f,x⟩
def funPart (x : Expr) (a : State) : Part .eval := ⟨.eval,fun z => (z.1,ap z.2 x),a⟩

/-- Positions evaluated before outer reduction. Descent to a child already in final form appears
only in the demand tree. -/
def focus : ∀ i : Mode, Config i → Option (Part i)
  | .start, .inl _ => none
  | .start, .inr z => some (part .executing z)
  | .eval, (n,e) =>
    match form e with
    | .seq x y => some (part (.seqFirst y) (n,x))
    | .run r h x => some (part (.underRun r) (n,h,x))
    | .app f x =>
      if value f then
        match form f with
        | .prim .readSTRef => some (part .matchRead (n,x))
        | .app g a =>
          match form g with
          | .prim .caseUnit => some (part (.unitScrutinee x) (n,a))
          | .prim .writeSTRef => some (part (.matchWrite x) (n,a))
          | .prim .eqSTRef =>
            match form a with
            | .location r i => some (part (.eqRight r i) (n,x))
            | _ => some (part (.eqLeft x) (n,a))
          | .app u b => match form u with
            | .prim .caseBool => some (part (.boolScrutinee a x) (n,b))
            | _ => none
          | _ => none
        | _ => none
      else some (funPart x (n,f))
    | _ => none
  | .exec r, (n,h,e) =>
    if value e then
      match form e with
      | .app f x => match form f with
        | .get => some (part (.forceGet r h) (n,x))
        | .app g a => match form g with
          | .prim .bind => some (part (.underBind r x) (n,h,a))
          | .set => some (part (.forceSet r h x) (n,a))
          | _ => none
        | _ => none
      | _ => none
    else some (part (.ordinary r h) (n,e))

variable {A : Type} {record : ∀ i, Config i → Config i → A → A} {a b c : A}

def Moves (record : ∀ i, Config i → Config i → A → A) (i : Mode) (x : Config i) (a : A)
    (y : Config i) (b : A) : Prop :=
  ready i x = false ∧ ∀ p, focus i x = some p → ready p.mode p.arg = false →
    ∃ z, WithST.dyn.Tick record p.mode p.arg a z b ∧ y = p.plug z

theorem app_not_value {f : Expr} (h : value f = false) (x : Expr) :
    value (ap f x) = false := by
  unfold value at *
  change (match form f with
    | .prim .caseUnit | .prim .caseBool | .prim .bind | .prim .writeSTRef | .prim .modifySTRef
    | .prim .modifySTRef' | .prim .eqSTRef | .prim .pure | .prim .newSTRef | .get | .set => true
    | .app g _ => match form g with
      | .prim .caseBool | .prim .bind | .set => true
      | _ => false
    | _ => false) = false
  cases he : form f <;> rw [he] at h <;> try contradiction
  case app g a =>
    dsimp only at h ⊢
    cases hg : form g <;> rw [hg] at h <;> try contradiction
    case prim p => cases p <;> first | rfl | contradiction
    all_goals rfl
  all_goals rfl

private theorem root_focus {x y : Config i} (h : WithST.dyn.root i x y) :
    ready i x = false ∧ ∀ p, focus i x = some p → ready p.mode p.arg ≠ false := by
  rcases h with ⟨r | r⟩ | h
  · cases r; exact ⟨rfl,fun _ h => nomatch h⟩
  · cases r; exact ⟨rfl,fun _ h => nomatch h⟩
  cases h <;> refine ⟨rfl, ?_⟩ <;> intro p hp <;> cases hp
  all_goals first | exact fun h => Bool.noConfusion (show true = false from h)
                  | (rename_i hv; intro h; exact absurd (final_value hv) (by rw [show value _ = false from h]; decide))

private theorem frame_focus (f : ST.Erased.Frame i j) {x : Config i}
    (no : ready i x = false) : focus j (ST.Erased.fill f x) = some (part f x) := by
  cases f <;> try rfl
  case ordinary =>
    obtain ⟨n,e⟩ := x
    change value e = false at no
    simp only [ST.Erased.fill,focus,no, Bool.false_eq_true, ↓reduceIte]
  case eqLeft rhs =>
    obtain ⟨n,e⟩ := x
    change value e = false at no
    unfold value at no
    simp only [ST.Erased.fill, eqSTRef, focus, show form (ap (ap (op .eqSTRef) e) rhs) =
      .app (ap (op .eqSTRef) e) rhs from rfl, show value (ap (op .eqSTRef) e) = true from rfl,
      show form (ap (op .eqSTRef) e) = .app (op .eqSTRef) e from rfl,
      show form (op .eqSTRef) = .prim .eqSTRef from rfl, ↓reduceIte]
    cases he : form e <;> rw [he] at no <;> first | rfl | contradiction

abbrev Frame := WithST.dyn.Frame
abbrev wrap {i j : Mode} (f : Frame i j) (x : Config i) : Config j := WithST.dyn.fill f x

theorem wrap_pending {x : Config i} (f : Frame i j) (no : ready i x = false) :
    ready j (wrap f x) = false := by
  rcases f with ⟨u | u⟩ | f
  · exact app_not_value no u
  · cases u
  · change ready j (ST.Erased.fill f x) = false
    cases f <;> try rfl
    case ordinary =>
      obtain ⟨n,e⟩ := x
      change value e = false at no
      unfold value at no
      simp only [ST.Erased.fill,ready]
      cases he : form e <;> rw [he] at no <;> try rfl
      case app g a =>
        dsimp only at no ⊢
        cases hg : form g <;> rw [hg] at no <;> try rfl
        case prim p => cases p <;> first | rfl | contradiction

private theorem wrap_focus {x : Config i} (f : Frame i j) (no : ready i x = false) :
    focus j (wrap f x) = some ⟨i,wrap f,x⟩ := by
  rcases f with ⟨u | u⟩ | f
  · obtain ⟨n,e⟩ := x
    change value e = false at no
    change focus .eval (n,ap e u) = some (funPart u (n,e))
    simp only [focus,show form (ap e u) = .app e u from rfl,no,
      Bool.false_eq_true,↓reduceIte]
  · cases u
  · exact frame_focus f no

theorem moves {i : WithST.dyn.Mode} {x y : WithST.dyn.Config i}
    (h : WithST.dyn.Tick record i x a y b) : Moves record i x a y b := by
  induction h with
  | root r =>
    obtain ⟨no,stop⟩ := root_focus r
    exact ⟨no,fun p eq h => False.elim (stop p eq h)⟩
  | @under i j x _ y _ f h ih =>
    refine ⟨wrap_pending f ih.1,fun p hp _ => ?_⟩
    rw [← Option.some.inj ((wrap_focus f ih.1).symm.trans hp)]
    exact ⟨y,h,rfl⟩

theorem invert {x : Config i} {y : Config j} (f : Frame i j)
    (h : WithST.dyn.Tick record j (wrap f x) a y b) (no : ready i x = false) :
    ∃ z, WithST.dyn.Tick record i x a z b ∧ y = wrap f z :=
  (moves h).2 _ (wrap_focus f no) no

private theorem app_inj {f x g y : Expr} : ap f x = ap g y ↔ f = g ∧ x = y :=
  ⟨fun h => Form.app.inj (congrArg form h),fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩

private theorem loc_inj {r i t j : Nat} : loc (m := 0) r i = loc t j ↔ r = t ∧ i = j :=
  ⟨fun h => Form.location.inj (congrArg form h),fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩

private theorem op_inj {a b : ST.Prim} : op (m := 0) a = op b ↔ a = b :=
  ⟨fun h => Form.prim.inj (congrArg form h),fun h => h ▸ rfl⟩

private theorem run_inj {r s : Nat} {h k : Heap 0} {x y : Expr} :
    run r h x = run s k y ↔ r = s ∧ h = k ∧ x = y :=
  ⟨fun e => Form.run.inj (congrArg form e),fun ⟨e,a,b⟩ => e ▸ a ▸ b ▸ rfl⟩

private theorem seq_inj {x y u v : Expr} : seq x y = seq u v ↔ x = u ∧ y = v :=
  ⟨fun h => Form.seq.inj (congrArg form h),fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩

private theorem lam_inj {a b : Term 1} : Untyped.lam a = Untyped.lam b ↔ a = b :=
  ⟨fun h => congrFun (eq_of_heq (Tree.node.inj h).2) (),fun h => h ▸ rfl⟩

private theorem root_unique {x y x' z : Config i}
    (a : WithST.dyn.root i x y) (b : WithST.dyn.root i x' z)
    (eq : x = x') : y = z := by
  rcases a with ⟨r | r⟩ | r <;> cases r
  all_goals rcases b with ⟨r | r⟩ | r <;> cases r
  all_goals
    simp only [cast_eq,Prod.mk.injEq,Sum.inl.injEq,caseUnit,caseBool,ret,bindM,newSTRef,readSTRef,
      writeSTRef,getRef,setRef,eqSTRef,app_inj,op_inj,loc_inj,run_inj,seq_inj,
      ST.Prim.boolVal.injEq,lam_inj,true_and] at eq
    revert eq
    try simp only [and_imp]
    intros
    subst_vars
    first
      | rfl | contradiction | (rename_i h; cases congrArg form h)
      | (rename_i h _; cases congrArg form h) | (rename_i h; cases Fin.ext h; rfl)

/-- Root and contextual reductions do not compete. Within a context `focus` uniquely determines
the child. -/
theorem tick_unique {i : WithST.dyn.Mode} {x y z : WithST.dyn.Config i}
    (u : WithST.dyn.Tick record i x a y b) (v : WithST.dyn.Tick record i x a z c) :
    y = z ∧ b = c := by
  induction u generalizing c with
  | root r =>
    cases v with
    | root s => obtain rfl := root_unique r s rfl; exact ⟨rfl,rfl⟩
    | under f t =>
      have no := (moves t).1
      exact False.elim ((root_focus r).2 _ (wrap_focus f no) no)
  | under f t ih =>
    obtain ⟨_,s,rfl⟩ := invert f v (moves t).1
    obtain ⟨rfl,rfl⟩ := ih s
    exact ⟨rfl,rfl⟩

theorem tick_of_step {x y : Config i} (h : Step i x y) :
    WithST.dyn.Tick (fun _ _ _ (_ : Unit) => ()) i x () y () := by
  obtain ⟨_,E,_,_,r,rfl,rfl⟩ := WithST.dyn.step_iff.mp h
  exact .context E r

theorem root_of_step {i : WithST.dyn.Mode} {x y : WithST.dyn.Config i} (h : Step i x y)
    (stop : ∀ p, focus i x = some p → ready p.mode p.arg = true) :
    WithST.dyn.root i x y := by
  cases tick_of_step h with
  | root r => exact r
  | under f t =>
    have no := (moves t).1
    exact Bool.noConfusion (no.symm.trans (stop _ (wrap_focus f no)))

def Halt (i : Mode) (x : Config i) := ¬ ∃ y, Step i x y

theorem halt_of_ready {x : Config i} (h : ready i x = true) : Halt i x := by
  rintro ⟨y,s⟩
  have no := (moves (tick_of_step s)).1
  exact Bool.noConfusion (h.symm.trans no)

/-- If the inner demand gets stuck, the remaining segment is empty. Return outward only upon
reaching a final form. `b` is the trace after observing the root in the same step. -/
theorem split {n : Nat} (f : Frame i j) {x : Config i} {z : Config j}
    (h : WithST.dyn.Segment record j n (wrap f x) a z c) (stop : Halt j z) :
    ∃ l r y b, l + r = n ∧ WithST.dyn.Segment record i l x a y b ∧ Halt i y ∧
      WithST.dyn.Segment record j r (wrap f y) b z c ∧ (ready i y = true ∨ r = 0) := by
  induction n generalizing x a with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h.zero
    refine ⟨0,0,x,a,rfl,.nil,?_,.nil,.inr rfl⟩
    rintro ⟨y,s⟩
    exact stop ⟨_,.under f s⟩
  | succ n ih =>
    cases hx : ready i x with
    | true => exact ⟨0,n+1,x,a,Nat.zero_add _,.nil,halt_of_ready hx,h,.inl hx⟩
    | false =>
      obtain ⟨_,_,t,u⟩ := h.uncons
      obtain ⟨v,t',rfl⟩ := invert f t hx
      obtain ⟨l,r,y,b,len,left,hy,right,ok⟩ := ih u
      exact ⟨l+1,r,y,b,by omega,.cons t' left,hy,right,ok⟩

/-- `begin` covers ordinary evaluation and ST execution; `dispatch` covers application of a value
and execution of an action. A separate right-operand phase prevents selecting it before
evaluating the left operand of a comparison. -/
inductive Phase where
  | begin | dispatch | right | finish

def phases {i j : Mode} : Frame i j → Phase × Phase
  | .inl _ => (.begin,.dispatch)
  | .inr f => match f with
    | .ordinary .. => (.begin,.dispatch)
    | .executing | .seqFirst .. | .underRun .. => (.begin,.finish)
    | .eqLeft .. => (.dispatch,.right)
    | .eqRight .. => (.right,.finish)
    | .unitScrutinee .. | .boolScrutinee .. | .underBind .. | .matchRead | .matchWrite ..
    | .forceGet .. | .forceSet .. => (.dispatch,.finish)

/-- Measure for descent to evaluation positions. Never descend directly into lambda bodies or
stores. -/
def size : ∀ {i}, Tree (Untyped.ops ⊕ₛ target).container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => size (c true) + size (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) c => size (c true) + size (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) c => size (c none) + 1
  | _, _ => 1
termination_by structural _ t => t

private def rank (p : Phase) (i : Mode) (x : Config i) : Nat :=
  let s := match i,x with
    | .eval, (_,e) | .exec _, (_,_,e) | .start, .inr (_,e) => size e
    | .start, .inl _ => 0
  6*s + match p with
    | .begin => match i with | .start => 5 | .exec _ => 4 | .eval => 3
    | .dispatch => 2
    | .right => 1
    | .finish => 0

theorem size_app (e x : Expr) : size (ap e x) = size e + size x + 1 := rfl
theorem size_seq (e x : Expr) : size (seq e x) = size e + size x + 1 := rfl
private theorem size_run (r h) (e : Expr) : size (run r h e) = size e + 1 := rfl

private theorem smaller (f : Frame i j) (x : Config i) :
    rank .begin i x < rank (phases f).1 j (wrap f x) ∧
    rank (phases f).2 j (wrap f x) < rank (phases f).1 j (wrap f x) := by
  rcases f with f | f
  · cases f with
    | embed u =>
      rcases u with u | u
      · obtain ⟨n,e⟩ := x
        change 6*size e+3 < 6*size (ap e u)+3 ∧ 6*size (ap e u)+2 < 6*size (ap e u)+3
        change Expr at u
        rw [size_app]
        omega
      · cases u
  · change rank .begin i x < rank (phases (.inr f)).1 j (ST.Erased.fill f x) ∧
      rank (phases (.inr f)).2 j (ST.Erased.fill f x) <
        rank (phases (.inr f)).1 j (ST.Erased.fill f x)
    cases f <;> obtain ⟨n,e⟩ := x <;> try obtain ⟨h,e⟩ := e
    all_goals
      simp only [rank,phases,ST.Erased.fill,caseUnit,caseBool,bindM,readSTRef,writeSTRef,
        getRef,setRef,eqSTRef,size_app,size_seq,size_run]
      omega

def Pending (p : Phase) (j : Mode) (x : Config j) : Prop :=
  ∃ i, ∃ (f : Frame i j) (u : Config i), (phases f).1 = p ∧ wrap f u = x

/-- Index demand trees separately by erased segment length and the node count used in
reconstruction. `blocked` has only the failed child; `resume` has a successor only for a child
in final form. -/
inductive Requests (record : ∀ i, Config i → Config i → A → A) :
    Phase → ∀ i, Config i → A → Config i → A → Nat → Nat → Prop where
  | endPoint {p i x a} : ¬ Pending p i x → Halt i x → Requests record p i x a x a 0 1
  | advance {p i x a y b z c n k} :
      ¬ Pending p i x → WithST.dyn.Tick record i x a y b →
      Requests record .begin i y b z c n k → Requests record p i x a z c (n+1) (k+1)
  | blocked {i j x a y b n k} (f : Frame i j) :
      Requests record .begin i x a y b n k → ready i y = false → Halt j (wrap f y) →
      Requests record (phases f).1 j (wrap f x) a (wrap f y) b n (k+1)
  | resume {i j x a y b z c l r k m} (f : Frame i j) :
      Requests record .begin i x a y b l k → ready i y = true →
      Requests record (phases f).2 j (wrap f y) b z c r m →
      Requests record (phases f).1 j (wrap f x) a z c (l+r) (k+m+1)

private theorem lex_lt {l r x y : Nat} (h : l < r ∨ l = r ∧ x < y) :
    Prod.Lex (· < ·) (· < ·) (l,x) (r,y) := by
  rcases h with h | ⟨rfl,h⟩
  · exact .left _ _ h
  · exact .right _ h

private theorem build (p : Phase) {j : Mode} {x z : Config j} {a c : A} {n : Nat}
    (s : WithST.dyn.Segment record j n x a z c) (stop : Halt j z) :
    ∃ k, Requests record p j x a z c n k := by
  by_cases h : Pending p j x
  · obtain ⟨i,f,u,rfl,rfl⟩ := h
    obtain ⟨l,r,y,b,rfl,left,hy,right,ok⟩ := split f s stop
    have small := smaller f u
    obtain ⟨k,t⟩ := build .begin left hy
    cases hr : ready i y with
    | true =>
      have dec : r < l+r ∨
          (r = l+r ∧ rank (phases f).2 j (wrap f y) < rank (phases f).1 j (wrap f u)) := by
        cases l with
        | zero =>
          obtain ⟨rfl,rfl⟩ := left.zero
          exact .inr ⟨(Nat.zero_add _).symm,small.2⟩
        | succ => exact .inl (by omega)
      obtain ⟨m,v⟩ := build (phases f).2 right stop
      exact ⟨_,.resume f t hr v⟩
    | false =>
      have er := ok.resolve_left (by simp [hr])
      subst r
      obtain ⟨rfl,rfl⟩ := right.zero
      exact ⟨_,.blocked f t hr stop⟩
  · cases n with
    | zero =>
      obtain ⟨rfl,rfl⟩ := s.zero
      exact ⟨_,.endPoint h stop⟩
    | succ =>
      obtain ⟨_,_,t,u⟩ := s.uncons
      obtain ⟨_,v⟩ := build .begin u stop
      exact ⟨_,.advance h t v⟩
termination_by (n,rank p j x)
decreasing_by
  all_goals simp_wf; subst_vars; apply lex_lt; omega

theorem ofTerminal {x : Config i} {z : Config i × A}
    (h : Derives (WithST.dyn.traces record i x a) z) (stop : Halt i z.1) :
    ∃ n k, Requests record .begin i x a z.1 z.2 n k := by
  obtain ⟨n,s⟩ := Dynamics.segment_of_traces h
  exact ⟨n,build .begin s stop⟩

theorem ofHalt {x : Config i} (stop : Halt i x) :
    ∃ k, Requests (fun _ _ _ u => u) .begin i x () x () 0 k :=
  build .begin .nil stop

theorem Requests.segment {p x y n k} (t : Requests record p i x a y b n k) :
    WithST.dyn.Segment record i n x a y b ∧ Halt i y := by
  induction t with
  | endPoint _ stop => exact ⟨.nil,stop⟩
  | advance _ s _ ih => exact ⟨.cons s ih.1,ih.2⟩
  | blocked f _ _ stop ih => exact ⟨ih.1.under f,stop⟩
  | resume f _ _ _ left right => exact ⟨(left.1.under f).append right.1,right.2⟩

/-- Building and decomposing demand trees preserves both segment endpoints and the observation
trace. Endpoints include final and stuck configurations. Inputs need not be typed. -/
theorem terminal_iff {x : Config i} {z : Config i × A} :
    (Derives (WithST.dyn.traces record i x a) z ∧ Halt i z.1) ↔
      ∃ n k, Requests record .begin i x a z.1 z.2 n k := by
  constructor
  · exact fun h => ofTerminal h.1 h.2
  · rintro ⟨_,_,t⟩
    exact ⟨t.segment.1.traces,t.segment.2⟩

def functionFrame (x : Expr) : Frame .eval .eval :=
  .inl (.embed (i := ()) (j := ()) (.inl x))

/-- Even if an application is already final, the function position gets a proper subtree. -/
theorem Requests.function {p x y n k} {s : Nat} {g u : Expr}
    (t : Requests record p i x a y b n k) (hp : p = .begin)
    (hx : (⟨i,x⟩ : Sigma Config) = ⟨.eval,s,ap g u⟩) :
    ∃ v c l m, Requests record .begin .eval (s,g) a v c l m ∧ m < k := by
  cases hx
  have pending : Pending .begin .eval (s,ap g u) :=
    ⟨.eval,functionFrame u,(s,g),rfl,rfl⟩
  subst p
  generalize eq : (s,ap g u) = w at t
  generalize he : Phase.begin = q at t
  cases t with
  | endPoint no _ | advance no _ _ =>
    exact False.elim (no (he ▸ eq ▸ pending))
  | @blocked i _ x _ _ _ _ _ f child _ _ | @resume i _ x _ _ _ _ _ _ _ _ _ f child _ _ =>
    rcases f with f | f
    · cases f with
      | embed a =>
        rcases a with a | a
        · obtain ⟨r,e⟩ := x
          change (s,ap g u) = (r,ap e a) at eq
          have h := congrArg form (Prod.mk.inj eq).2
          change Form.app g u = Form.app e a at h
          cases h
          cases (Prod.mk.inj eq).1
          exact ⟨_,_,_,_,child,by omega⟩
        · cases a
    · cases f <;> first | contradiction | cases eq

theorem Requests.ordinary {s r h e z l k}
    (t : Requests record .begin (.exec r) (s,h,e) a z b l k) :
    ∃ v c n m, Requests record .begin .eval (s,e) a v c n m ∧ m < k := by
  have pending : Pending .begin (.exec r) (s,h,e) :=
    ⟨.eval,.inr (.ordinary r h),(s,e),rfl,rfl⟩
  generalize eq : (s,h,e) = w at t
  generalize he : Phase.begin = q at t
  cases t with
  | endPoint no _ | advance no _ _ =>
    exact False.elim (no (he ▸ eq ▸ pending))
  | @blocked i _ x _ _ _ _ _ f child _ _ | @resume i _ x _ _ _ _ _ _ _ _ _ f child _ _ =>
    rcases f with f | f
    · cases f
    · cases f <;> try contradiction
      case ordinary =>
        obtain ⟨_,_⟩ := x
        cases eq
        exact ⟨_,_,_,_,child,by omega⟩

/-- Only leading type abstractions and applications stay at the same node under erasure. Thus it
suffices to count consecutive type constructs, excluding type interiors and lambda bodies. -/
def depth : ∀ {i}, Tree (SystemF.ops ⊕ₛ WithST.ops).container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .tabs)) c => depth (c ()) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) c => depth (c true) + 1
  | _, _ => 0
termination_by structural _ t => t

open ST.Runtime (Scope)

/-- Use the induction hypothesis for the same demand only immediately under `tabs` and `tapp`.
Even when the type variable count changes, the result of type argument substitution needs no
reevaluation. -/
inductive Peel (L : Scope) : ∀ {m n}, Instrumented.Term L m → Instrumented.Term L n → Prop where
  | tabs {n} (e : Instrumented.Term L (n+1)) : Peel L e (SystemF.tabs e)
  | tapp {n} (e : Instrumented.Term L n) (T) : Peel L e (SystemF.tapp e T)

theorem Peel.decreases {L : Scope} {m n} {d : Instrumented.Term L m}
    {e : Instrumented.Term L n} (h : Peel L d e) : depth d < depth e := by
  cases h <;> exact Nat.lt_succ_self _

/-- Child demands may change scope, annotations and evaluation judgment. For the parent's own
demand remove one type construct invisible under erasure. Well-founded induction allows both
kinds of call together. -/
theorem restore_induction
    (P : Phase → ∀ i, Config i → A → Config i → A → ∀ L n, Instrumented.Term L n → Prop)
    (step : ∀ {p i x a y b l k}, Requests record p i x a y b l k →
      (∀ {q j u c v d r m}, Requests record q j u c v d r m → m < k →
        ∀ L n e, P q j u c v d L n e) →
      ∀ L n e, (∀ m d, Peel L (m := m) d e → P p i x a y b L m d) →
        P p i x a y b L n e)
    {p i x a y b l k} (t : Requests record p i x a y b l k)
    (L n e) : P p i x a y b L n e := by
  induction k using Nat.strongRecOn generalizing p i x a y b l L n with
  | ind k outer =>
    generalize h : depth e = w
    induction w using Nat.strongRecOn generalizing n with
    | ind w inner =>
      refine step t ?_ L n e ?_
      · intro q j u c v d r m child lt
        exact fun L' n' e' => outer m lt child L' n' e'
      · intro m d peel
        exact inner (depth d) (h ▸ peel.decreases) m d rfl

end Languages.SystemF.WithST.Demand

namespace Languages.SystemF.WithST

theorem step_unique {i : WithST.dyn.Mode} {x y z : WithST.dyn.Config i}
    (u : WithST.dyn.Step i x y) (v : WithST.dyn.Step i x z) : y = z :=
  (Demand.tick_unique (Demand.tick_of_step u) (Demand.tick_of_step v)).1

end Languages.SystemF.WithST
