import ExtensibleTypeSystem

/-!
System F (call by name as in Harper, Practical Foundations for Programming Languages, §16.1).
`Tm E n m` denotes terms in scope of `n` type variables and `m` term variables. Type
abstraction weakens environment types; type application substitutes the type argument for the
last type variable. Evaluation operates on closed terms with evaluation contexts only in
function position of term and type applications.
-/
namespace Languages.SystemF
open ETS ETS.Binding
open TwoLevel (Cat)

abbrev Syntax := Signature (TwoLevel.scopes Unit)
inductive Op : Cat → Type where
  | arr : Op .ty
  | all : Op .ty
  | lam : Op .tm
  | app : Op .tm
  | tabs : Op .tm
  | tapp : Op .tm

local notation "tySlot[" n "]" => TwoLevel.Slot.type (fun _ => n)
local notation "tmSlot[" n "," m "]" => TwoLevel.Slot.term (fun _ => n) m

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .arr => ⟨Bool, ⟪tySlot[0], tySlot[0]⟫⟩
    | .all => ⟨Unit, ⟪tySlot[1]⟫⟩
    | .lam => ⟨Bool, ⟪tySlot[0], tmSlot[0,1]⟫⟩
    | .app => ⟨Bool, ⟪tmSlot[0,0], tmSlot[0,0]⟫⟩
    | .tabs => ⟨Unit, ⟪tmSlot[1,0]⟫⟩
    | .tapp => ⟨Bool, ⟪tmSlot[0,0], tySlot[0]⟫⟩

abbrev Ty (E : Syntax) (n : Nat) := TwoLevel.Ty (ops ⊕ₛ E) (fun _ => n)
abbrev Tm (E : Syntax) (n m : Nat) := TwoLevel.Tm (ops ⊕ₛ E) (fun _ => n) m
abbrev Env (E : Syntax) (n m : Nat) := Fin m → Ty E n
variable {E : Syntax} {n m p k : Nat}

def tvar (i : Fin n) : Ty E n := TwoLevel.tvar _ () i
def var (i : Fin m) : Tm E n m := TwoLevel.var _ i
def arr (A B : Ty E n) : Ty E n := (ops ⊕ₛ E).node (.inl .arr) ⟪A, B⟫
def all (A : Ty E (n+1)) : Ty E n := (ops ⊕ₛ E).node (.inl .all) ⟪A⟫
def lam (A : Ty E n) (e : Tm E n (m+1)) : Tm E n m :=
  (ops ⊕ₛ E).node (.inl .lam) ⟪A, e⟫
def app (f x : Tm E n m) : Tm E n m := (ops ⊕ₛ E).node (.inl .app) ⟪f, x⟫
def tabs (e : Tm E (n+1) m) : Tm E n m := (ops ⊕ₛ E).node (.inl .tabs) ⟪e⟫
def tapp (f : Tm E n m) (A : Ty E n) : Tm E n m := (ops ⊕ₛ E).node (.inl .tapp) ⟪f, A⟫

def renameTy (ρ : Fin n → Fin p) (A : Ty E n) : Ty E p := TwoLevel.rename _ (fun _ => ρ) A
def substTy (σ : Fin n → Ty E p) (A : Ty E n) : Ty E p := TwoLevel.subst _ (fun _ => σ) A
def rename (ρ : Fin n → Fin p) (r : Fin m → Fin k) (e : Tm E n m) : Tm E p k :=
  TwoLevel.rename _ ((fun _ => ρ),r) e
def subst (σ : Fin n → Ty E p) (s : Fin m → Tm E p k) (e : Tm E n m) : Tm E p k :=
  TwoLevel.subst _ ((fun _ => σ),s) e

inductive Judgment (E : Syntax) where
  | has {n m : Nat} (Γ : Env E n m) (e : Tm E n m) (A : Ty E n)

local notation:40 Γ:41 " ⊢ " e:41 " ∶ " A:41 => Judgment.has Γ e A
local infixr:70 " ⇒ₜ " => arr
local infixl:75 " ·ₐ " => app

/-- Rule parameters. `Derives` handles recursion over derivations after composition. -/
inductive Rule (E : Syntax) where
  | varTy (n m : Nat) (Γ : Env E n m) (i : Fin m)
  | lamTy (n m : Nat) (Γ : Env E n m) (A : Ty E n) (e : Tm E n (m+1)) (B : Ty E n)
  | appTy (n m : Nat) (Γ : Env E n m) (f x : Tm E n m) (A B : Ty E n)
  | tabsTy (n m : Nat) (Γ : Env E n m) (e : Tm E (n+1) m) (A : Ty E (n+1))
  | tappTy (n m : Nat) (Γ : Env E n m) (e : Tm E n m) (B : Ty E n) (A : Ty E (n+1))

def typing : Rule E → IC (Judgment E)
  | .varTy _ _ Γ i => [] ─── Γ ⊢ var i ∶ Γ i
  | .lamTy _ _ Γ A e B => [snoc Γ A ⊢ e ∶ B] ─── Γ ⊢ lam A e ∶ A ⇒ₜ B
  | .appTy _ _ Γ f x A B => [Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B
  | .tabsTy _ _ Γ e A => [(fun i => renameTy Fin.castSucc (Γ i)) ⊢ e ∶ A] ─── Γ ⊢ tabs e ∶ all A
  | .tappTy _ _ Γ e B A => [Γ ⊢ e ∶ all A] ─── Γ ⊢ tapp e B ∶ substTy (snoc tvar B) A

abbrev Closed (E : Syntax) := Tm E 0 0
inductive Frame (E : Syntax) where
  | appC (x : Closed E)
  | tappC (A : Ty E 0)

def fill : Frame E → Closed E → Closed E
  | .appC x, f => f ·ₐ x
  | .tappC A, f => tapp f A

inductive Root : Closed E → Closed E → Prop where
  | beta A e x : Root (lam A e ·ₐ x) (subst tvar (fun _ => x) e)
  | typeBeta e A : Root (tapp (tabs e) A) (subst (snoc tvar A) Fin.elim0 e)

abbrev Component (E : Syntax) := Fragment (Judgment E) (fun _ : Unit => Closed E)
def host (E : Syntax) : Component E where
  rules := IC.collect typing
  values _ := IC.facts fun x => (∃ A e, x.2 = lam A e) ∨ ∃ e, x.2 = tabs e
  Frame _ _ _ _ := Frame E
  fill _ _ := fill
  root _ _ _ _ _ := Root

def assemble (E : Syntax) (extra : Component E) : Language :=
  (host E ⊕ₗ extra).language (T := fun _ => Ty E 0) () (fun _ => Judgment.has Fin.elim0)

def Base := assemble (.empty _) .empty
end Languages.SystemF
