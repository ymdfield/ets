import Languages.SystemFC.LocalState.Erased.Erasure

/-! Erased judgments. Ordinary evaluation shares the next region ID but takes no active heap
argument. Execution manipulates cells of just one region. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding Term

inductive Mode where
  | eval
  | exec (r : Nat)

abbrev Config : Mode → Type
  | .eval => Nat × Expr
  | .exec _ => Nat × Heap × Expr

def ret (x : Term m) := Term.app (.prim .pure) x
def bindM (x k : Term m) := Term.app (.app (.prim .bind) x) k
def write (x y : Term m) := Term.app (.app (.prim .writeSTRef) x) y
def compareRef (x y : Term m) := Term.app (.app (.prim .eqSTRef) x) y
abbrev empty : Heap := ⟨0,Fin.elim0⟩
def allocate (h : Heap) (x : Expr) : Heap := ⟨h.1+1, snoc h.2 x⟩
def update (h : Heap) (i : Fin h.1) (x : Expr) : Heap :=
  ⟨h.1,fun j => if i = j then x else h.2 j⟩

def con (k : Symbol .constructor) (c : Nat) (xs : Fin d → Expr) : Expr :=
  (List.ofFn xs).foldl Term.app (Nat.repeat Term.force c (.data k))

/-- In constructor argument sequences all evidence arguments precede all term arguments. -/
inductive Head : Expr → Prop where
  | data : Head (.data k)
  | force : Head x → Head (.force x)

inductive Spine : Expr → Prop where
  | head : Head x → Spine x
  | app : Spine f → Spine (.app f x)

inductive Value : Expr → Prop where
  | lam : Value (.lam b)
  | delay : Value (.delay b)
  | data : Spine t → Value t
  | prim : Value (.prim p)
  | loc : Value (.loc r i)
  | pure : Value (ret x)
  | new : Value (.app (.prim .newSTRef) x)
  | partialBind : Value (.app (.prim .bind) x)
  | partialWrite : Value (.app (.prim .writeSTRef) x)
  | partialModify : Value (.app (.prim .modifySTRef) x)
  | partialStrict : Value (.app (.prim .modifySTRef') x)
  | partialEq : Value (.app (.prim .eqSTRef) x)
  | bind : Value (bindM m k)
  | get : Value (.get x)
  | set : Value (.set x y)

theorem Value.con (k c) (xs : Fin d → Expr) : Value (Erased.con k c xs) := by
  have hd : Head (Nat.repeat Term.force c (.data k)) := by
    induction c with
    | zero => exact .data
    | succ c ih => exact .force ih
  suffices ∀ (l : List Expr) (f : Expr), Spine f → Spine (l.foldl Term.app f) from
    .data (this _ _ (.head hd))
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun _ h => ih _ (.app h)

def Ready : ∀ i, Config i → Prop
  | .eval, (_,x) => Value x
  | .exec _, (_,_,m) => ∃ x, m = ret x

inductive Frame : Mode → Mode → Type where
  | app (x : Expr) : Frame .eval .eval
  | force : Frame .eval .eval
  | cases (ks : Alternatives z) (d : Fin z → Nat) (rhs : ∀ i, Term (0+d i)) : Frame .eval .eval
  | underRun (r) : Frame (.exec r) .eval
  | ordinary (h : Heap) : Frame .eval (.exec r)
  | underBind (k : Expr) : Frame (.exec r) (.exec r)
  | matchRead : Frame .eval .eval
  | matchWrite (y : Expr) : Frame .eval .eval
  | forceGet (h : Heap) : Frame .eval (.exec r)
  | forceSet (h : Heap) (y : Expr) : Frame .eval (.exec r)
  | eqLeft (y : Expr) : Frame .eval .eval
  | eqRight (r i : Nat) : Frame .eval .eval
  | seqFirst (y : Expr) : Frame .eval .eval

def fill : ∀ {i j}, Frame i j → Config i → Config j
  | _,_,.app x, (n,f) => (n,.app f x)
  | _,_,.force, (n,t) => (n,.force t)
  | _,_,.cases ks d rhs, (n,t) => (n,.cases ks d t rhs)
  | _,_,.underRun r, (n,h,m) => (n,.run r h.2 m)
  | _,_,.ordinary h, (n,m) => (n,h,m)
  | _,_,.underBind k, (n,h,m) => (n,h,bindM m k)
  | _,_,.matchRead, (n,x) => (n,.app (.prim .readSTRef) x)
  | _,_,.matchWrite y, (n,x) => (n,write x y)
  | _,_,.forceGet h, (n,x) => (n,h,.get x)
  | _,_,.forceSet h y, (n,x) => (n,h,.set x y)
  | _,_,.eqLeft y, (n,x) => (n,compareRef x y)
  | _,_,.eqRight r i, (n,y) => (n,compareRef (.loc r i) y)
  | _,_,.seqFirst y, (n,x) => (n,.seq x y)

def modifyBody (beforeWrite : Term 1 → Term 1 → Term 1) (ref f : Expr) :=
  let x := Term.app (f.rename Fin.elim0) (.var 0)
  bindM (.app (.prim .readSTRef) ref) (.lam (beforeWrite x (write (ref.rename Fin.elim0) x)))

inductive Root : ∀ i, Config i → Config i → Prop where
  | beta : Root .eval (n,.app (.lam b) x) (n,b.subst (fun _ => x))
  | cBeta : Root .eval (n,.force (.delay b)) (n,b)
  | iota {ks : Alternatives z} {d : Fin z → Nat} {rhs : ∀ j, Term (0+d j)}
      (i : Fin z) (c : Nat) (xs : Fin (d i) → Expr) :
      Root .eval (n,.cases ks d (con (ks.val i) c xs) rhs)
        (n,(rhs i).subst (joinVec Term.var xs))
  | enter : Root .eval (n,.app (.prim .runST) p) (n+1,.run n empty.2 p)
  | exit : Root .eval (n,.run r h (ret x)) (n,x)
  | bindPure : Root (.exec r) (n,h,bindM (ret x) f) (n,h,.app f x)
  | newRef : Root (.exec r) (n,h,.app (.prim .newSTRef) x)
      (n,allocate h x,ret (.loc r h.1))
  | read : Root .eval (n,.app (.prim .readSTRef) (.loc r i)) (n,.get (.loc r i))
  | writeRef : Root .eval (n,write (.loc r i) y)
      (n,bindM (.set (.loc r i) y) (.lam (ret (.data unitCon))))
  | get (h : Heap) (i : Fin h.1) : Root (.exec r) (n,h,.get (.loc r i.val)) (n,h,ret (h.2 i))
  | set (h : Heap) (i : Fin h.1) : Root (.exec r) (n,h,.set (.loc r i.val) x)
      (n,update h i x,ret (.loc r i.val))
  | modify : Root .eval (n,.app (.app (.prim .modifySTRef) x) f) (n,modifyBody (fun _ y => y) x f)
  | modify' : Root .eval (n,.app (.app (.prim .modifySTRef') x) f) (n,modifyBody .seq x f)
  | force : Value x → Root .eval (n,.seq x y) (n,y)
  | compare : Root .eval (n,compareRef (.loc r i) (.loc s j))
      (n,.data (boolCon (decide (r = s ∧ i = j))))

def dyn : Dynamics where
  Mode := Mode
  Config := Config
  Frame := Frame
  fill := fill
  root := Root
  finalRules := IC.facts fun z => Ready z.1 z.2

theorem final_iff {i : Mode} {x : Config i} : dyn.Final i x ↔ Ready i x := by
  constructor
  · rintro ⟨⟨p⟩,_⟩; exact p
  · exact fun p => .apply ⟨p⟩ (fun j => nomatch j)

end Languages.SystemFC.WithST.Erased
