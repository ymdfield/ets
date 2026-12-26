import ExtensibleTypeSystem

/-!
Simply typed lambda calculus with one ground type and function types. `Tm E m` denotes terms
in scope of `m` term variables. Call-by-name evaluation operates on closed terms and evaluates
only the function position of applications. β-reduction substitutes the argument without
evaluating it.
-/
namespace Languages.STLC
open ETS ETS.Binding
open TwoLevel (Cat)

abbrev Syntax := Signature (TwoLevel.scopes Empty)
inductive Op : Cat → Type where
  | base : Op .ty
  | arr : Op .ty
  | lam : Op .tm
  | app : Op .tm

local notation "tySlot" => TwoLevel.Slot.type (fun _ => 0)
local notation "tmSlot[" m "]" => TwoLevel.Slot.term (fun _ => 0) m

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .base => ⟨Empty, ⟪⟫⟩
    | .arr => ⟨Bool, ⟪tySlot, tySlot⟫⟩
    | .lam => ⟨Bool, ⟪tySlot, tmSlot[1]⟫⟩
    | .app => ⟨Bool, ⟪tmSlot[0], tmSlot[0]⟫⟩

abbrev Ty (E : Syntax) := TwoLevel.Ty (ops ⊕ₛ E) (fun _ => 0)
abbrev Tm (E : Syntax) (m : Nat) := TwoLevel.Tm (ops ⊕ₛ E) (fun _ => 0) m
abbrev Env (E : Syntax) (m : Nat) := Fin m → Ty E
variable {E : Syntax} {m k : Nat}

def var (i : Fin m) : Tm E m := TwoLevel.var _ i
def base : Ty E := (ops ⊕ₛ E).node (.inl .base) ⟪⟫
def arr (A B : Ty E) : Ty E := (ops ⊕ₛ E).node (.inl .arr) ⟪A, B⟫
def lam (A : Ty E) (e : Tm E (m+1)) : Tm E m := (ops ⊕ₛ E).node (.inl .lam) ⟪A, e⟫
def app (f x : Tm E m) : Tm E m := (ops ⊕ₛ E).node (.inl .app) ⟪f, x⟫

def rename (r : Fin m → Fin k) (e : Tm E m) : Tm E k :=
  TwoLevel.rename _ (γ := (fun _ => 0,m)) ((fun _ => id),r) e
def subst (s : Fin m → Tm E k) (e : Tm E m) : Tm E k :=
  TwoLevel.subst _ (γ := (fun _ => 0,m)) (TwoLevel.tvar _,s) e

inductive Judgment (E : Syntax) where
  | has {m : Nat} (Γ : Env E m) (e : Tm E m) (A : Ty E)

local notation:40 Γ:41 " ⊢ " e:41 " ∶ " A:41 => Judgment.has Γ e A
local infixr:70 " ⇒ₜ " => arr
local infixl:75 " ·ₐ " => app

/-- Rule parameters. `Derives` handles recursion over derivations after composition. -/
inductive Rule (E : Syntax) where
  | varTy (m : Nat) (Γ : Env E m) (i : Fin m)
  | lamTy (m : Nat) (Γ : Env E m) (A : Ty E) (e : Tm E (m+1)) (B : Ty E)
  | appTy (m : Nat) (Γ : Env E m) (f x : Tm E m) (A B : Ty E)

def typing : Rule E → IC (Judgment E)
  | .varTy _ Γ i => [] ─── Γ ⊢ var i ∶ Γ i
  | .lamTy _ Γ A e B => [snoc Γ A ⊢ e ∶ B] ─── Γ ⊢ lam A e ∶ A ⇒ₜ B
  | .appTy _ Γ f x A B => [Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B

abbrev Closed (E : Syntax) := Tm E 0
inductive Frame (E : Syntax) where
  | appC (x : Closed E)

def fill : Frame E → Closed E → Closed E
  | .appC x, f => f ·ₐ x

inductive Root : Closed E → Closed E → Prop where
  | beta A e x : Root (lam A e ·ₐ x) (subst (fun _ => x) e)

abbrev Component (E : Syntax) := Fragment (Judgment E) (fun _ : Unit => Closed E)
def host (E : Syntax) : Component E where
  rules := IC.collect typing
  values _ := IC.facts fun x => ∃ A e, x.2 = lam A e
  Frame _ _ _ _ := Frame E
  fill _ _ := fill
  root _ _ _ _ _ := Root

def assemble (E : Syntax) (extra : Component E) : Language :=
  (host E ⊕ₗ extra).language (T := fun _ => Ty E) () (fun _ => Judgment.has Fin.elim0)

def Base := assemble (.empty _) .empty
end Languages.STLC
