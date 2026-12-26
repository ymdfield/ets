import ExtensibleTypeSystem.Libraries.Container

/-!
Syntax where visible variable sorts vary by category. The parent category determines the child
positions `p`, each of which determines the child's category and scope. Add constructors
solely by taking sums of `Signature`s. For the identity and composition laws of environment
operations it suffices to prove the variable and child-position cases.
-/
namespace ETS.Binding

structure Scopes (C : Type) where
  Scope : C → Type
  Var : (s : C) → Scope s → Type
  Slot : C → Type
  target : ∀ {s}, Slot s → C
  down : ∀ {s} (p : Slot s), Scope s → Scope (target p)

variable {C : Type} {B : Scopes C}

structure Signature (B : Scopes C) where
  Op : C → Type
  children : ∀ {s}, Op s → IC.Positions (B.Slot s)

namespace Signature
def empty (B : Scopes C) : Signature B where
  Op _ := Empty
  children a := nomatch a

def sum (A E : Signature B) : Signature B where
  Op s := A.Op s ⊕ E.Op s
  children := Sum.elim A.children E.children

variable (A : Signature B)

def container : IC (Sigma B.Scope) where
  Shape i := B.Var i.1 i.2 ⊕ A.Op i.1
  Pos
    | .inl _ => Empty
    | .inr a => (A.children a).1
  next := fun {i} a => match a with
    | .inl _ => Empty.elim
    | .inr a => fun p =>
      let q := (A.children a).2 p
      ⟨B.target q, B.down q i.2⟩

abbrev Term (s : C) (γ : B.Scope s) := Tree A.container ⟨s,γ⟩
variable {s : C} {γ δ θ : B.Scope s}

def var (i : B.Var s γ) : A.Term s γ := .node (.inl i) (fun p => Empty.elim p)
def node (a : A.Op s) (ts : ∀ p, Tree A.container (A.container.next (i := ⟨s,γ⟩) (.inr a) p)) :
    A.Term s γ := .node (.inr a) ts

/-- Embed base and public API trees into syntax extended with runtime forms. The original syntax
rules determine each node's child positions and binder counts. -/
def extendRight {F P : Signature B} (R : Signature B) {i}
    (t : Tree (F.sum P).container i) : Tree (F.sum (P.sum R)).container i :=
  match t with
  | .node (.inl v) _ => .node (.inl v) (fun p => nomatch p)
  | .node (.inr (.inl a)) cs => .node (.inr (.inl a)) (fun j => extendRight R (cs j))
  | .node (.inr (.inr a)) cs => .node (.inr (.inr (.inl a))) (fun j => extendRight R (cs j))
termination_by structural t

theorem extendRight_var {F P : Signature B} (R : Signature B) (x : B.Var s γ) :
    extendRight R ((F.sum P).var x) = (F.sum (P.sum R)).var x := by
  apply congrArg (Tree.node _)
  funext j; cases j

/-- Specify the position in the sum from which to use a dependency's constructors. -/
class inductive Path (A : Signature B) : Signature B → Type 1 where
  | here : Path A A
  | left {D E : Signature B} : Path A D → Path A (D.sum E)
  | right {D E : Signature B} : Path A E → Path A (D.sum E)

/-- Children use the target syntax of the injection and may therefore contain constructors from
other components. -/
def Path.node {A D : Signature B} (path : Path A D) (a : A.Op s)
    (ts : ∀ p : (A.children a).1, let q := (A.children a).2 p
      D.Term (B.target q) (B.down q γ)) : D.Term s γ :=
  go path fun op cs => D.node op cs
where
  go {E : Signature B} (p : Path A E)
      (put : ∀ op : E.Op s, (∀ i : (E.children op).1, let q := (E.children op).2 i
        D.Term (B.target q) (B.down q γ)) → D.Term s γ) : D.Term s γ :=
    match p with
    | .here => put a ts
    | .left x => go x fun op => put (.inl op)
    | .right x => go x fun op => put (.inr op)

abbrev Env (B : Scopes C) := ∀ s, B.Scope s → B.Scope s → Type

/-- `image` gives variable images; `lift` transports an environment into a child's scope. -/
structure Action (M : Env B) where
  image : ∀ {s γ δ}, M s γ δ → B.Var s γ → A.Term s δ
  lift : ∀ {s γ δ} (p : B.Slot s), M s γ δ → M (B.target p) (B.down p γ) (B.down p δ)

namespace Action
variable {A : Signature B} {M N P : Env B}
    (a : A.Action M) (b : A.Action N) (c : A.Action P)

private def walk {i : Sigma B.Scope} {δ : B.Scope i.1} (f : M i.1 i.2 δ)
    (t : Tree A.container i) : A.Term i.1 δ :=
  match t with
  | .node (.inl x) _ => a.image f x
  | .node (.inr op) ts => A.node op fun p =>
      walk (a.lift ((A.children op).2 p) f) (ts p)
termination_by structural t

def run (f : M s γ δ) (t : A.Term s γ) : A.Term s δ := a.walk f t

theorem run_node (f : M s γ δ) (op : A.Op s) (ts) :
    a.run f (A.node op ts) =
      A.node op (fun p => a.run (a.lift ((A.children op).2 p) f) (ts p)) := rfl

theorem identity (unit : ∀ s γ, M s γ γ)
    (v : ∀ s γ x, a.image (unit s γ) x = A.var x)
    (u : ∀ s γ (p : B.Slot s), a.lift p (unit s γ) = unit _ _)
    (t : A.Term s γ) : a.run (unit s γ) t = t := by
  refine Tree.rec (motive := fun i t => a.walk (unit i.1 i.2) t = t) ?_ t
  rintro i (x | op) ts ih
  · have e : ts = (fun p => Empty.elim p) := funext fun p => nomatch p
    rw [e]; exact v _ _ x
  · apply congrArg (Tree.node (R := A.container) (i := i) (.inr op))
    funext p
    change a.walk (a.lift ((A.children op).2 p) (unit _ _)) (ts p) = _
    rw [u]; exact ih p

theorem compose (comp : ∀ {s γ δ θ}, M s γ δ → N s δ θ → P s γ θ)
    (v : ∀ {s γ δ θ} (f : M s γ δ) (g : N s δ θ) x,
      b.run g (a.image f x) = c.image (comp f g) x)
    (u : ∀ {s γ δ θ} (p : B.Slot s) (f : M s γ δ) (g : N s δ θ),
      comp (a.lift p f) (b.lift p g) = c.lift p (comp f g))
    (f : M s γ δ) (g : N s δ θ) (t : A.Term s γ) :
    b.run g (a.run f t) = c.run (comp f g) t := by
  refine Tree.rec (motive := fun i t => ∀ {δ θ} (f : M i.1 i.2 δ) (g : N i.1 δ θ),
    b.run g (a.walk f t) = c.walk (comp f g) t) ?_ t f g
  rintro i (x | op) ts ih δ θ f g
  · exact v f g x
  · apply congrArg (Tree.node (R := A.container) (i := ⟨i.1,θ⟩) (.inr op))
    funext p
    refine (ih p (a.lift ((A.children op).2 p) f) (b.lift ((A.children op).2 p) g)).trans ?_
    exact congrArg (fun e => c.walk e (ts p)) (u ((A.children op).2 p) f g)

/-- Environment maps preserving variable images and extension under binders commute with syntax
extension. -/
theorem extendRight {F G : Signature B} (R : Signature B)
    (src : (F.sum G).Action M) (dst : (F.sum (G.sum R)).Action N)
    (map : ∀ {s γ δ}, M s γ δ → N s γ δ)
    (v : ∀ {s γ δ} (f : M s γ δ) x,
      Signature.extendRight R (src.image f x) = dst.image (map f) x)
    (u : ∀ {s γ δ} (p : B.Slot s) (f : M s γ δ),
      map (src.lift p f) = dst.lift p (map f))
    (f : M s γ δ) (t : (F.sum G).Term s γ) :
    Signature.extendRight R (src.run f t) = dst.run (map f) (Signature.extendRight R t) := by
  refine Tree.rec (motive := fun i t => ∀ {δ} (f : M i.1 i.2 δ),
    Signature.extendRight R (src.walk f t) = dst.walk (map f) (Signature.extendRight R t)) ?_ t f
  rintro i (x | op | op) ts ih δ f
  · exact v f x
  all_goals
    apply congrArg (Tree.node _)
    funext p
    refine (ih p (src.lift _ f)).trans ?_
    exact congrArg (fun e => dst.walk e (Signature.extendRight R (ts p))) (u _ f)
end Action
end Signature
end ETS.Binding

namespace ETS
scoped infixr:27 " ⊕ₛ " => Binding.Signature.sum
end ETS
