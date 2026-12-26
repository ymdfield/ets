import Languages.SystemFC.API.Prompt

/-! Fixed-tag control and control0. The captured segment's endpoints have equal variable counts
but may differ in local declarations. Intermediate evaluation judgments range over all
composed frames. -/
namespace Languages.SystemFC.Control
open ETS ETS.Binding Mode Judgment Prompt

inductive Op : Cat → Type where
  | capture (q : Form) (tag : Nat) : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .capture .. => ⟨Bool ⊕ Unit, Sum.elim ⟪slot .ty 0 0 0,slot .ty 0 0 0⟫ ⟪slot .tm 0 0 0⟫⟩

instance {E : Syntax} : Decl ops E where
  get a := nomatch a

variable {E : Syntax} [path : Signature.Path ops E]

def capture (q : Form) (t : Nat) (A B : Ty E n) (f : Tm E n u m) : Tm E n u m :=
  path.right.node (.capture q t) fun
    | .inl true => inScope A
    | .inl false => inScope B
    | .inr _ => inScope f

namespace Runtime
inductive Op : Cat → Type where
  | unhandled (tag : Nat) : Op .tm
  | barrier (tag : Nat) : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .unhandled _ | .barrier _ => ⟨Empty, Empty.elim⟩

instance : Decl ops E where
  get a := nomatch a

variable [rt : Signature.Path ops E]
def unhandled (t : Nat) : Tm E n u m := rt.right.node (.unhandled t) ⟪⟫
def barrier (t : Nat) : Tm E n u m := rt.right.node (.barrier t) ⟪⟫
end Runtime

open Control.Runtime
variable [Signature.Path Prompt.ops E] [Signature.Path Runtime.ops E]

def stopAt (n t : Nat) : ∀ i, (Config E i → Config E i) → Prop
  | .eval l _ _ _, a => l = n ∧ ∃ p B, a = delim p t B
  | .val .., _ | .top, _ => False

/-- Racket Reference §10.4.1. Remove the delimiter only when both forms carry a 0. -/
def reinstall (p q : Form) (t : Nat) (B : Ty E n) (e : Tm E n u m) :=
  match p,q with
  | .zero,.zero => e
  | _,_ => delim p t B e

def rules (answers : Answers E) : IC (Judgment E) :=
  (⋃ᵢ n : Nat, ⋃ᵢ u : Nat, ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E n u m,
   ⋃ᵢ q : Form, ⋃ᵢ t : Nat, ⋃ᵢ A : Ty E n, ⋃ᵢ B : Ty E n, ⋃ᵢ f : Tm E n u m,
   IC.collect fun _ : PLift (answerAt answers t B) =>
     [kind Γ A .star, has Γ f (fn (fn A B) B)] ─── has Γ (capture q t A B f) A) ⊕ᵢ
  (⋃ᵢ t : Nat, ⋃ᵢ A : Ty E 0,
    ([kind .empty A .star] ─── has .empty (unhandled t) A) ⊕ᵢ
    ([kind .empty A .star] ─── has .empty (barrier t) A))

/-- `body` expresses filling the segment by term variable substitution. `top` distinguishes
capture across type abstraction from absence of a matching delimiter. -/
inductive Root (seg : Segments (Config E)) : ∀ i, Config E i → Config E i → Prop where
  | take (Γ Δ : Env E n u m) (body : Tm E n u (m+1)) (k : Tm E n u m → Tm E n u m)
      (p q : Form) (t : Nat) (A B : Ty E n) (f : Tm E n u m) :
    seg (stopAt n t) (eval n u m Δ) (eval n u m Γ) k →
    (∀ x, subst tvar cvar (snoc var x) body = k x) →
    Root seg (eval n u m Γ) (delim p t B (k (capture q t A B f))) (reinstall p q t B (app f (lam A body)))
  | missing (Δ : Env E 0 0 0) (k : Tm E 0 0 0 → Tm E 0 0 0)
      (q : Form) (t : Nat) (A B : Ty E 0) (f : Tm E 0 0 0) :
    seg (stopAt 0 t) (eval 0 0 0 Δ) (eval 0 0 0 .empty) k →
    Root seg top (k (capture q t A B f)) (unhandled t)
  | crossBinder (Δ : Env E (n+1) 0 0) (k : Tm E (n+1) 0 0 → Tm E 0 0 0)
      (q : Form) (t : Nat) (A B : Ty E (n+1)) (f : Tm E (n+1) 0 0) :
    seg (stopAt (n+1) t) (eval (n+1) 0 0 Δ) (eval 0 0 0 .empty) k →
    Root seg top (k (capture q t A B f)) (barrier t)

def component {M : Type} {C : M → Type} (f : Mode E → M) (same : ∀ i, Config E i = C (f i))
    (answers : Answers E) : Fragment (Judgment E) C :=
  Fragment.embed f same (rules answers)
    (fun _ => ⋃ᵢ t : Nat, ([] ─── ⟨top,unhandled t⟩) ⊕ᵢ ([] ─── ⟨top,barrier t⟩))
    (fun _ _ _ _ => Empty) (fun _ _ {_ _} a => nomatch a)
    (fun _ _ _ _ seg => Root seg)

end Languages.SystemFC.Control
