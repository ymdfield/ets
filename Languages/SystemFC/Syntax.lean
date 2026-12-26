import ExtensibleTypeSystem

/-!
JFP 2016 Figure 4 and Appendix A.1. Number variables from the outside in and append binders at
the end. Trees over `ops ⊕ₛ E` give the entire syntax. `Visibility` handles variables and
scope changes at each child. Typing is a judgment independent of this tree.
-/
namespace Languages.SystemFC
open ETS ETS.Binding

inductive Kind where | star | arr (a b : Kind)
def Kind.arity : Kind → Nat
  | .star => 0
  | .arr _ k => k.arity + 1

inductive Role where | N | R | P
open Role
def Role.Subrole (s r : Role) : Prop := s = N ∨ r = P ∨ s = r

/-- Type families and axioms have fixed arity per symbol. Number symbols within each sort. -/
inductive Space where
  | dataType | newtype | constructor | family (arity : Nat) | axiomName (arity : Nat) | extension
structure Symbol (s : Space) where
  index : Nat
  deriving DecidableEq

/-- Syntax requires unique branches; typing against global declarations requires exhaustiveness. -/
abbrev Alternatives (z : Nat) := {ks : Fin z → Symbol .constructor // Function.Injective ks}

inductive Cat where | head | ty | co | tm | globalDecl | localDecl | subject
open Cat
def sees : Cat → Cat → Prop
  | ty,ty | co,ty | co,co | tm,ty | tm,co | tm,tm | globalDecl,ty | localDecl,ty
  | subject,ty | subject,co | subject,tm => True
  | _,_ => False

def V : Visibility Cat where
  sees := sees
  self := by intro s t; cases s <;> cases t <;> simp [sees]
  trans := by intro s t u; cases s <;> cases t <;> cases u <;> simp [sees]

abbrev Syntax := Signature V.scopes
def scope {s : Cat} (n u m : Nat) : V.Scope s
  | ty,_ => n
  | co,_ => u
  | tm,_ => m
  | _,_ => 0

def slot {s : Cat} (t : Cat) (n u m : Nat)
    (incl : ∀ v, V.sees t v → V.sees s v := by intro v; cases v <;> simp [V,sees]) : V.Slot s :=
  ⟨t, scope n u m, incl⟩

inductive Op : Cat → Type where
  | arrow : Op head
  | implies : Op head
  | equality (k : Kind) (r : Role) : Op head
  | dataTy (i : Symbol .dataType) : Op head
  | newTy (i : Symbol .newtype) : Op head
  | constant : Op ty
  | tyapp : Op ty
  | all (k : Kind) : Op ty
  | family {p} (f : Symbol (.family p)) : Op ty
  | refl : Op co
  | phantom : Op co
  | sym : Op co
  | trans : Op co
  | tyConCo (p : Nat) : Op co
  | familyCo {p} (f : Symbol (.family p)) : Op co
  | appCo : Op co
  | allCo (k : Kind) : Op co
  | axiomCo {p} (a : Symbol (.axiomName p)) : Op co
  | nth (i : {j : Nat // 0 < j}) : Op co
  | left : Op co
  | right : Op co
  | inst : Op co
  | sub : Op co
  | lam : Op tm
  | tabs (k : Kind) : Op tm
  | cabs (k : Kind) (r : Role) : Op tm
  | dataCon (i : Symbol .constructor) : Op tm
  | app : Op tm
  | tapp : Op tm
  | capp : Op tm
  | castTm : Op tm
  | contra : Op tm
  | cases {z} (ks : Alternatives z) (b c d : Fin z → Nat) : Op tm

local notation "T" => slot ty 0 0 0
local notation "C" => slot co 0 0 0
local notation "M" => slot tm 0 0 0

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .arrow | .implies | .equality .. | .dataTy _ | .newTy _ => ⟨Empty, Empty.elim⟩
    | .constant => ⟨Unit, ⟪slot head 0 0 0⟫⟩
    | .tyapp => ⟨Bool, ⟪T,T⟫⟩
    | .all _ => ⟨Unit, ⟪slot ty 1 0 0⟫⟩
    | @Op.family p _ => ⟨Fin p, fun _ => T⟩
    | .refl => ⟨Unit, ⟪T⟫⟩
    | .phantom => ⟨Bool, ⟪T,T⟫⟩
    | .sym | .nth _ | .left | .right | .sub => ⟨Unit, ⟪C⟫⟩
    | .trans | .appCo => ⟨Bool, ⟪C,C⟫⟩
    | .tyConCo p => ⟨Unit ⊕ Fin p, Sum.elim ⟪slot head 0 0 0⟫ (fun _ => C)⟩
    | @Op.familyCo p _ => ⟨Fin p, fun _ => C⟩
    | .allCo _ => ⟨Unit, ⟪slot co 1 0 0⟫⟩
    | @Op.axiomCo p _ => ⟨Fin p, fun _ => T⟩
    | .inst => ⟨Bool, ⟪C,T⟫⟩
    | .lam => ⟨Bool, ⟪T,slot tm 0 0 1⟫⟩
    | .tabs _ => ⟨Unit, ⟪slot tm 1 0 0⟫⟩
    | .cabs .. => ⟨Bool ⊕ Unit, Sum.elim ⟪T,T⟫ ⟪slot tm 0 1 0⟫⟩
    | .dataCon _ => ⟨Empty, Empty.elim⟩
    | .app => ⟨Bool, ⟪M,M⟫⟩
    | .tapp => ⟨Bool, ⟪M,T⟫⟩
    | .capp | .castTm => ⟨Bool, ⟪M,C⟫⟩
    | .contra => ⟨Bool, ⟪C,T⟫⟩
    | @Op.cases z _ b c d => ⟨Bool ⊕ Fin z, Sum.elim ⟪T,M⟫ fun i => slot tm (b i) (c i) (d i)⟩

abbrev TyConst (E : Syntax) := (ops ⊕ₛ E).Term head (scope 0 0 0)
abbrev Ty (E : Syntax) (n : Nat) := (ops ⊕ₛ E).Term ty (scope n 0 0)
abbrev Co (E : Syntax) (n u : Nat) := (ops ⊕ₛ E).Term co (scope n u 0)
abbrev Tm (E : Syntax) (n u m : Nat) := (ops ⊕ₛ E).Term tm (scope n u m)
abbrev GlobalDecl (E : Syntax) (n : Nat) := (ops ⊕ₛ E).Term globalDecl (scope n 0 0)
abbrev LocalDecl (E : Syntax) (n : Nat) := (ops ⊕ₛ E).Term localDecl (scope n 0 0)
abbrev Subject (E : Syntax) (n u m : Nat) := (ops ⊕ₛ E).Term subject (scope n u m)

variable {E : Syntax} {n u m p z : Nat}

/-- Transport only indices between scopes with the same visible variable counts. -/
def inScope {s : Cat} {γ δ : V.Scope s} (x : (ops ⊕ₛ E).Term s γ)
    (same : γ = δ := by first | rfl | funext v h; cases v <;> first | rfl | contradiction) :
    (ops ⊕ₛ E).Term s δ := same ▸ x

def tvar (i : Fin n) : Ty E n := (ops ⊕ₛ E).var ⟨⟨trivial⟩,i⟩
def cvar (i : Fin u) : Co E n u := (ops ⊕ₛ E).var ⟨⟨trivial⟩,i⟩
def var (i : Fin m) : Tm E n u m := (ops ⊕ₛ E).var ⟨⟨trivial⟩,i⟩
def arrow : TyConst E := (ops ⊕ₛ E).node (.inl .arrow) ⟪⟫
def implies : TyConst E := (ops ⊕ₛ E).node (.inl .implies) ⟪⟫
def equality (k : Kind) (r : Role) : TyConst E := (ops ⊕ₛ E).node (.inl (.equality k r)) ⟪⟫
def dataTy (i : Symbol .dataType) : TyConst E := (ops ⊕ₛ E).node (.inl (.dataTy i)) ⟪⟫
def newTy (i : Symbol .newtype) : TyConst E := (ops ⊕ₛ E).node (.inl (.newTy i)) ⟪⟫
def constant (h : TyConst E) : Ty E n := (ops ⊕ₛ E).node (.inl .constant) ⟪inScope h⟫
def tyapp (a b : Ty E n) : Ty E n := (ops ⊕ₛ E).node (.inl .tyapp) ⟪inScope a,inScope b⟫
def all (k : Kind) (a : Ty E (n+1)) : Ty E n := (ops ⊕ₛ E).node (.inl (.all k)) ⟪inScope a⟫
def family (f : Symbol (.family p)) (xs : Fin p → Ty E n) : Ty E n :=
  (ops ⊕ₛ E).node (.inl (.family f)) fun i => inScope (xs i)
def refl (a : Ty E n) : Co E n u := (ops ⊕ₛ E).node (.inl .refl) ⟪inScope a⟫
def phantom (a b : Ty E n) : Co E n u := (ops ⊕ₛ E).node (.inl .phantom) ⟪inScope a,inScope b⟫
def sym (g : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .sym) ⟪inScope g⟫
def trans (g h : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .trans) ⟪inScope g,inScope h⟫
def tyConCo (p : Nat) (h : TyConst E) (gs : Fin p → Co E n u) : Co E n u :=
  (ops ⊕ₛ E).node (.inl (.tyConCo p)) fun
    | .inl _ => inScope h
    | .inr i => inScope (gs i)
def familyCo (f : Symbol (.family p)) (gs : Fin p → Co E n u) : Co E n u :=
  (ops ⊕ₛ E).node (.inl (.familyCo f)) fun i => inScope (gs i)
def appCo (g h : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .appCo) ⟪inScope g,inScope h⟫
def allCo (k : Kind) (g : Co E (n+1) u) : Co E n u :=
  (ops ⊕ₛ E).node (.inl (.allCo k)) ⟪inScope g⟫
def axiomCo (a : Symbol (.axiomName p)) (xs : Fin p → Ty E n) : Co E n u :=
  (ops ⊕ₛ E).node (.inl (.axiomCo a)) fun i => inScope (xs i)
def nth (i : Nat) (g : Co E n u) (pos : 0 < i := by exact Nat.succ_pos _) : Co E n u :=
  (ops ⊕ₛ E).node (.inl (.nth ⟨i,pos⟩)) ⟪inScope g⟫
def left (g : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .left) ⟪inScope g⟫
def right (g : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .right) ⟪inScope g⟫
def inst (g : Co E n u) (a : Ty E n) : Co E n u := (ops ⊕ₛ E).node (.inl .inst) ⟪inScope g,inScope a⟫
def sub (g : Co E n u) : Co E n u := (ops ⊕ₛ E).node (.inl .sub) ⟪inScope g⟫
def lam (a : Ty E n) (e : Tm E n u (m+1)) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl .lam) ⟪inScope a,inScope e⟫
def tabs (k : Kind) (e : Tm E (n+1) u m) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl (.tabs k)) ⟪inScope e⟫
def cabs (k : Kind) (r : Role) (a b : Ty E n) (e : Tm E n (u+1) m) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl (.cabs k r)) fun
    | .inl true => inScope a
    | .inl false => inScope b
    | .inr _ => inScope e
def dataCon (i : Symbol .constructor) : Tm E n u m := (ops ⊕ₛ E).node (.inl (.dataCon i)) ⟪⟫
def app (f x : Tm E n u m) : Tm E n u m := (ops ⊕ₛ E).node (.inl .app) ⟪inScope f,inScope x⟫
def tapp (f : Tm E n u m) (a : Ty E n) : Tm E n u m := (ops ⊕ₛ E).node (.inl .tapp) ⟪inScope f,inScope a⟫
def capp (f : Tm E n u m) (g : Co E n u) : Tm E n u m := (ops ⊕ₛ E).node (.inl .capp) ⟪inScope f,inScope g⟫
def castTm (x : Tm E n u m) (g : Co E n u) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl .castTm) ⟪inScope x,inScope g⟫
def contra (g : Co E n u) (a : Ty E n) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl .contra) ⟪inScope g,inScope a⟫
def cases (ks : Alternatives z) (b c d : Fin z → Nat) (a : Ty E n) (e : Tm E n u m)
    (rhs : ∀ i, Tm E (n+b i) (u+c i) (m+d i)) : Tm E n u m :=
  (ops ⊕ₛ E).node (.inl (.cases ks b c d)) fun
    | .inl true => inScope a
    | .inl false => inScope e
    | .inr i => inScope (rhs i)

variable {v w : Nat}

def renameTy (ρ : Fin n → Fin p) (a : Ty E n) : Ty E p :=
  V.rename (ops ⊕ₛ E) (fun
    | ty,_ => ρ
    | head,h | co,h | tm,h | globalDecl,h | localDecl,h | subject,h => nomatch h) a

def renameCo (ρ : Fin n → Fin p) (σ : Fin u → Fin v) (g : Co E n u) : Co E p v :=
  V.rename (ops ⊕ₛ E) (fun
    | ty,_ => ρ
    | co,_ => σ
    | head,h | tm,h | globalDecl,h | localDecl,h | subject,h => nomatch h) g

def substTy (σ : Fin n → Ty E p) (a : Ty E n) : Ty E p :=
  V.subst (ops ⊕ₛ E) (fun
    | ty,_ => σ
    | head,h | co,h | tm,h | globalDecl,h | localDecl,h | subject,h => nomatch h) a

def subst (σ : Fin n → Ty E p) (τ : Fin u → Co E p v) (θ : Fin m → Tm E p v w)
    (e : Tm E n u m) : Tm E p v w :=
  V.subst (ops ⊕ₛ E) (fun
    | ty,_ => fun i => inScope (σ i)
    | co,_ => fun i => inScope (τ i)
    | tm,_ => θ
    | head,h | globalDecl,h | localDecl,h | subject,h => nomatch h) e

def joinVec {α : Type} (x : Fin n → α) (y : Fin m → α) : Fin (n+m) → α :=
  Fin.addCases (motive := fun _ => α) x y
def bin (h : TyConst E) (x y : Ty E n) := tyapp (tyapp (constant h) x) y
def fn (x y : Ty E n) := bin arrow x y
def propTy (k : Kind) (r : Role) (x y : Ty E n) := bin (equality k r) x y
def tyApps (h : TyConst E) (xs : Fin p → Ty E n) : Ty E n :=
  (List.ofFn xs).foldl tyapp (constant h)
def con (i : Symbol .constructor) (ts : Fin p → Ty E n) (gs : Fin c → Co E n u)
    (xs : Fin d → Tm E n u m) : Tm E n u m :=
  (List.ofFn xs).foldl app ((List.ofFn gs).foldl capp ((List.ofFn ts).foldl tapp (dataCon i)))

end Languages.SystemFC
