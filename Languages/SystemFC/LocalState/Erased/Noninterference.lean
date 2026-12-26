import ExtensibleTypeSystem.Libraries.Noninterference
import Languages.SystemFC.LocalState.Erased.Dynamics

/-! While an evaluation position is unfinished, every whole step must step there. Use this
inversion to extract an ordinary evaluation segment including its root observation trace. -/
namespace Languages.SystemFC.WithST.Erased
open ETS
variable {i j : Mode}

private abbrev Part (j : Mode) := Σ i, Frame i j × Config i

open Classical in
private noncomputable def focus : ∀ i, Config i → Option (Part i)
  | .eval, (n,.app f x) =>
    if Value f then
      match f with
      | .prim .readSTRef => some ⟨_,.matchRead,n,x⟩
      | .app (.prim .writeSTRef) a => some ⟨_,.matchWrite x,n,a⟩
      | .app (.prim .eqSTRef) a =>
        match a with
        | .loc r i => some ⟨_,.eqRight r i,n,x⟩
        | _ => some ⟨_,.eqLeft x,n,a⟩
      | _ => none
    else some ⟨_,.app x,n,f⟩
  | .eval, (n,.force x) => some ⟨_,.force,n,x⟩
  | .eval, (n,.cases ks d x b) => some ⟨_,.cases ks d b,n,x⟩
  | .eval, (n,.seq x y) => some ⟨_,.seqFirst y,n,x⟩
  | .eval, (n,.run r h m) => some ⟨_,.underRun r,n,⟨_,h⟩,m⟩
  | .eval, _ => none
  | .exec _, (n,h,m) =>
    if Value m then
      match m with
      | .get x => some ⟨_,.forceGet h,n,x⟩
      | .set x y => some ⟨_,.forceSet h y,n,x⟩
      | .app (.app (.prim .bind) a) k => some ⟨_,.underBind k,n,h,a⟩
      | _ => none
    else some ⟨_,.ordinary h,n,m⟩

private theorem frame_focus (f : Frame i j) {x : Config i} (p : ¬ Ready i x) :
    focus j (fill f x) = some ⟨i,f,x⟩ := by
  cases f <;> rcases x with ⟨n,x⟩ <;> try rfl
  all_goals
    simp only [fill,write,compareRef]
    simp only [Ready] at p
    simp only [focus, p, Value.prim, Value.partialWrite, Value.partialEq,
      Value.bind, Value.get, Value.set, ↓reduceIte]
  all_goals first | rfl | (cases x <;> first | rfl | exact (p Value.loc).elim)

private theorem root_focus {x y : Config i} (h : Root i x y) :
    ∀ p, focus i x = some p → Ready p.1 p.2.2 := by
  cases h <;> intro p eq <;>
    simp only [focus,compareRef,write,Value.lam,Value.prim,Value.partialWrite,Value.partialModify,
      Value.partialStrict,Value.partialEq,Value.bind,Value.new,Value.get,Value.set,↓reduceIte] at eq
  all_goals cases eq <;> simp only [Ready]
  all_goals first | exact Value.delay | exact Value.con .. | exact Value.loc
                  | exact ⟨_,rfl⟩ | assumption

private theorem value_fn {f x : Expr} (v : Value (.app f x)) : Value f := by
  cases v
  case data h =>
    cases h with
    | head t => cases t
    | app s => exact .data s
  all_goals first | exact .prim | exact .partialBind

private theorem value_force {x : Expr} (v : Value (.force x)) : Value x := by
  cases v with
  | data s => cases s with
    | head t => cases t with
      | force h => exact .data (.head h)

private theorem not_prim {p} : ¬ Spine (.prim p) := by
  rintro ⟨t⟩; cases t

private theorem not_app {f x : Expr} (s : Spine (.app f x)) : Spine f := by
  cases s with
  | head t => cases t
  | app h => exact h

private theorem wrap_pending (f : Frame i j) {x : Config i} (p : ¬ Ready i x) :
    ¬ Ready j (fill f x) := by
  cases f <;> rcases x with ⟨n,x⟩ <;> simp only [fill,Ready] at * <;> intro h
  case app => exact p (value_fn h)
  case force => exact p (value_force h)
  case ordinary => obtain ⟨_,rfl⟩ := h; exact p .pure
  case underBind | forceGet | forceSet => obtain ⟨_,e⟩ := h; cases e
  all_goals
    cases h with
    | data s =>
      first
      | exact not_prim (not_app s)
      | exact not_prim (not_app (not_app s))
      | (cases s with | head t => cases t)

private theorem root_pending {x y : Config i} (h : Root i x y) : ¬ Ready i x := by
  cases h <;> simp only [Ready] <;> intro v
  case bindPure | newRef | get | set => obtain ⟨_,e⟩ := v; cases e
  all_goals
    cases v with
    | data s =>
      first
      | exact not_prim (not_app s)
      | exact not_prim (not_app (not_app s))
      | (cases not_app s with | head a => cases a)
      | (cases s with | head a => cases a <;> rename_i t <;> cases t)

variable {A : Type} {record : ∀ i, Config i → Config i → A → A} {a b : A}

theorem pending {i : dyn.Mode} {x y : dyn.Config i} (s : dyn.Step i x y) : ¬ Ready i x := by
  induction s with
  | root r => exact root_pending r
  | under f _ ih => exact wrap_pending f ih

private def unpack : Expr → Symbol .constructor × List Expr
  | .app f x => let (k,xs) := unpack f; (k,x::xs)
  | .force f => unpack f
  | .data k => (k,[])
  | _ => (unitCon,[])

private theorem unpack_con (k c) (xs : Fin d → Expr) :
    unpack (con k c xs) = (k,(List.ofFn xs).reverse) := by
  have fold (l : List Expr) (f : Expr) :
      unpack (l.foldl Term.app f) = ((unpack f).1,l.reverse ++ (unpack f).2) := by
    induction l generalizing f with
    | nil => simp
    | cons x l ih => simp [ih,unpack]
  have hd : unpack (Nat.repeat Term.force c (.data k)) = (k,[]) := by
    induction c with
    | zero => simp [Nat.repeat,unpack]
    | succ c ih => rw [Nat.repeat.eq_2,unpack,ih]
  simp [con,fold,hd]

private theorem root_unique {x y z : Config i} (s : Root i x y) (t : Root i x z) : y = z := by
  cases s
  case iota n ks d rhs i c xs =>
    generalize e : con _ _ _ = a at t
    cases t with
    | iota j b ys =>
      have h := congrArg unpack e
      simp only [unpack_con,Prod.mk.injEq,List.reverse_inj] at h
      cases ks.property h.1
      have eq : xs = ys := by
        funext p
        have he := congrArg (fun l : List Expr => l[p.val]?) h.2
        simpa [List.getElem?_ofFn,p.isLt] using he
      cases eq; rfl
  case get | set =>
    generalize e : Fin.val _ = a at t
    cases t <;> cases Fin.ext e <;> rfl
  all_goals cases t <;> rfl

private theorem root_only {i : dyn.Mode} {x y z : dyn.Config i}
    (h : Root i x y) (t : dyn.Step i x z) : y = z := by
  cases t with
  | root r => exact root_unique h r
  | under f s => exact (pending s (root_focus h _ (frame_focus f (pending s)))).elim

private theorem step_inside {j : dyn.Mode} {w z : dyn.Config j}
    (f : Frame i j) {x : Config i} (p : ¬ Ready i x) (s : dyn.Step j w z)
    (eq : focus j w = some ⟨i,f,x⟩) : ∃ y, dyn.Step i x y ∧ z = fill f y := by
  cases s with
  | root r => exact (p (root_focus r _ eq)).elim
  | under g t =>
    cases (frame_focus g (pending t)).symm.trans eq
    exact ⟨_,t,rfl⟩

theorem step_unique {i : dyn.Mode} {x y z : dyn.Config i}
    (s : dyn.Step i x y) (t : dyn.Step i x z) : y = z := by
  induction s with
  | root r => exact root_only r t
  | under f s ih =>
    obtain ⟨_,u,rfl⟩ := step_inside f (pending s) t (frame_focus f (pending s))
    exact congrArg (fill f) (ih u)

private theorem invert {j : dyn.Mode} (f : Frame i j) {x : Config i} {w z : dyn.Config j}
    (p : ¬ Ready i x) (s : dyn.Tick record j w a z b) (eq : focus j w = some ⟨i,f,x⟩) :
    ∃ y, dyn.Tick record i x a y b ∧ z = fill f y := by
  cases s with
  | root r => exact (p (root_focus r _ eq)).elim
  | @under k _ u a v b g t =>
    have e := (frame_focus g (pending t.step)).symm.trans eq
    cases e
    exact ⟨_,t,rfl⟩

local notation "inside" => plug (Frame := Frame) (C := Config) fill
variable {x : Config .eval} {z : Config j} {n : Nat}

/-- The last step may reach a value. Only shorter prefixes must remain unfinished. -/
theorem noninterference (E : Ctx Frame .eval j)
    (no : ∀ l, l < n → ∀ y c, dyn.Segment record .eval l x a y c → ¬ Ready .eval y) :
    dyn.Segment record j n (inside E x) a z b ↔
      ∃ y, dyn.Segment record .eval n x a y b ∧ z = inside E y :=
  Dynamics.Segment.context_iff (D := dyn) (fun i x => ¬ Ready i x) wrap_pending
    (fun f p t => invert f p t (frame_focus f p)) E no

theorem replay {k : Mode} (E : Ctx Frame .eval j) (F : Ctx Frame .eval k)
    (no : ∀ l, l < n → ∀ y c, dyn.Segment record .eval l x a y c → ¬ Ready .eval y)
    (s : dyn.Segment record j n (inside E x) a z b) :
    ∃ y, dyn.Segment record .eval n x a y b ∧ z = inside E y ∧
      dyn.Segment record k n (inside F x) a (inside F y) b := by
  obtain ⟨y,t,eq⟩ := (noninterference E no).mp s
  exact ⟨y,t,eq,t.context F⟩

theorem suspended_heap (f : Frame .eval (.exec r)) :
    ∃ h, ∀ x, (fill f x).2.1 = h := by cases f <;> exact ⟨_,fun _ => rfl⟩

end Languages.SystemFC.WithST.Erased
