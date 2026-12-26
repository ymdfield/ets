import Languages.SystemFC.System

/-! Delimiters with a fixed answer type per tag. Remove the delimiter when ordinary evaluation
finishes. -/
namespace Languages.SystemFC
open ETS ETS.Binding Mode Judgment

inductive Form where | regular | zero

namespace Prompt
inductive Op : Cat → Type where
  | answer (key : Symbol .extension) : Op .globalDecl
  | delim (form : Form) (tag : Nat) : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .answer _ => ⟨Unit, ⟪slot .ty 0 0 0⟫⟩
    | .delim .. => ⟨Bool, ⟪slot .ty 0 0 0, slot .tm 0 0 0⟫⟩

instance {E : Syntax} : Decl ops E where
  get a := nomatch a

abbrev Answers (E : Syntax) := Table (fun _ : Symbol .extension => Ty E 0)

variable {E : Syntax} [path : Signature.Path ops E]

def answer (key : Symbol .extension) (A : Ty E n) : GlobalDecl E n :=
  path.right.node (.answer key) ⟪inScope A⟫
def delim (p : Form) (t : Nat) (B : Ty E n) (e : Tm E n u m) : Tm E n u m :=
  path.right.node (.delim p t) ⟪inScope B,inScope e⟫

def answerAt (answers : Answers E) (t : Nat) (B : Ty E n) : Prop :=
  ∃ T, Table.declared answers answer (answer ⟨t⟩ T) ∧ B = renameTy Fin.elim0 T

inductive Frame (E : Syntax) : Mode E → Mode E → Type where
  | bound (Γ : Env E n u m) (p : Form) (t : Nat) (B : Ty E n) :
    Frame E (eval n u m Γ) (eval n u m Γ)

inductive Root (Final : ∀ i, Config E i → Prop) : ∀ i, Config E i → Config E i → Prop where
  | finish (Γ : Env E n u m) (p : Form) (t : Nat) (B : Ty E n) (v : Tm E n u m) :
    Final (eval n u m Γ) v → Root Final (eval n u m Γ) (delim p t B v) v

def component (answers : Answers E) : Component E where
  rules := ⋃ᵢ n : Nat, ⋃ᵢ u : Nat, ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E n u m,
    ⋃ᵢ p : Form, ⋃ᵢ t : Nat, ⋃ᵢ B : Ty E n, ⋃ᵢ e : Tm E n u m,
    IC.collect fun _ : PLift (answerAt answers t B) =>
      [has Γ e B] ─── has Γ (delim p t B e) B
  values _ := IC.empty _
  Frame _ _ := Frame E
  fill := fun _ _ {_ _} f => match f with
    | .bound _ p t B => delim p t B
  root _ v _ _ := Root v
end Prompt
end Languages.SystemFC
