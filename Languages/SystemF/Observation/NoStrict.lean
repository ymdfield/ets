import Languages.SystemF.Observation.Context

/-! Exclude only occurrences of `modifySTRef'` from public syntax, including partial applications
and occurrences under binders. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding ST.Erased
local notation "Σ₀" => (SystemF.ops ⊕ₛ source)
local notation "ι" => Signature.extendRight ST.ops

def NoStrict : ∀ {i}, Tree Σ₀.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.op p)))) _ => p ≠ .modifySTRef'
  | ⟨.tm,_⟩, .node _ c => ∀ j, NoStrict (c j)
termination_by structural _ t => t

namespace NoStrict
variable {n m : Nat}

theorem ty {γ} (A : TwoLevel.Ty Σ₀ γ) : NoStrict A := by simp only [NoStrict]

theorem prim {p} (h : p ≠ ST.Prim.modifySTRef') :
    NoStrict (ST.op (E := source) (n := n) (m := m) p) := h

theorem embed {i} (e : Tree (SystemF.ops ⊕ₛ Fix.ops).container i) : NoStrict (ι e) := by
  induction e with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · exact ty _
    rcases a with a | a | a
    · exact fun j => nomatch j
    · cases a <;> exact ih
    · cases a; exact fun j => nomatch j

def Contextual (A : Ty source 0) (e f : Closed source) :=
  ∀ C : Tm source 0 1, publicParts.Has (fun _ => A) C ST.unitTy → NoStrict C →
    (Converges 0 (compile (SystemF.subst tvar (fun _ => e) C)) ↔
     Converges 0 (compile (SystemF.subst tvar (fun _ => f) C)))

def ContextualPreservation :=
  ∀ (A : Ty Fix.ops 0) (e f : Closed Fix.ops),
    OK WithFix () e A → OK WithFix () f A → WithFix.Contextual A e f →
    Contextual (ι A) (ι e) (ι f)

def OldDefinability :=
  ∀ (A : Ty Fix.ops 0) (p : Closed source), Typed p (ι A) → NoStrict p →
    ∃ q : Closed Fix.ops, OK WithFix () q A ∧ Contextual (ι A) p (ι q)

end NoStrict
end Languages.SystemF.WithST
