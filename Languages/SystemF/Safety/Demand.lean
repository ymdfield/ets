import Languages.SystemF.Composition
import ExtensibleTypeSystem.Libraries.Noninterference

/-! Determine the unique evaluation position after erasure. A root step cannot compete with
a step in an unfinished child. -/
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

/-- Select the child to evaluate before the outer reduction. A step in an unfinished child
determines this position uniquely. -/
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
    y = z ∧ b = c :=
  Dynamics.Tick.unique (D := WithST.dyn) (fun i x => ready i x = false)
    (fun f p t => invert f t p) (fun s => (moves s.tick).1)
    (fun r s => root_unique r s rfl) (fun f p r => (root_focus r).2 _ (wrap_focus f p) p) u v

theorem root_of_step {i : WithST.dyn.Mode} {x y : WithST.dyn.Config i} (h : Step i x y)
    (stop : ∀ p, focus i x = some p → ready p.mode p.arg = true) :
    WithST.dyn.root i x y := by
  cases h.tick with
  | root r => exact r
  | under f t =>
    have no := (moves t).1
    exact Bool.noConfusion (no.symm.trans (stop _ (wrap_focus f no)))

def Halt (i : Mode) (x : Config i) := ¬ ∃ y, Step i x y

theorem halt_of_ready {x : Config i} (h : ready i x = true) : Halt i x := by
  rintro ⟨y,s⟩
  have no := (moves s.tick).1
  exact Bool.noConfusion (h.symm.trans no)

/-- Measure for descent to evaluation positions. Never descend directly into lambda bodies or
stores. -/
def size : ∀ {i}, Tree (Untyped.ops ⊕ₛ target).container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => size (c true) + size (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) c => size (c true) + size (c false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) c => size (c none) + 1
  | _, _ => 1
termination_by structural _ t => t

theorem size_app (e x : Expr) : size (ap e x) = size e + size x + 1 := rfl
theorem size_seq (e x : Expr) : size (seq e x) = size e + size x + 1 := rfl

def functionFrame (x : Expr) : Frame .eval .eval :=
  .inl (.embed (i := ()) (j := ()) (.inl x))

end Languages.SystemF.WithST.Demand

namespace Languages.SystemF.WithST

theorem step_unique {i : WithST.dyn.Mode} {x y z : WithST.dyn.Config i}
    (u : WithST.dyn.Step i x y) (v : WithST.dyn.Step i x z) : y = z :=
  (Demand.tick_unique u.tick v.tick).1

end Languages.SystemF.WithST
