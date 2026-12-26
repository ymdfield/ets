import Languages.SystemF.Observation.Context

/-! Exclude only occurrences of `modifySTRef'` from public syntax, including partial applications
and occurrences under binders. Prove the condition for simultaneous substitution since
contexts can use the hole arbitrarily often. -/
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
variable {n m k l : Nat}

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

private theorem renamed {i} (e : Tree Σ₀.container i) :
    ∀ {δ} (r : TwoLevel.Ren i.1 i.2 δ), NoStrict e → NoStrict (TwoLevel.rename Σ₀ r e) := by
  induction e with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    intro δ r h
    cases s
    · exact ty _
    rcases a with a | a
    · exact fun j => nomatch j
    change NoStrict (TwoLevel.rename Σ₀ r (Σ₀.node a c))
    unfold TwoLevel.rename
    erw [Signature.Action.run_node]
    rcases a with a | a | a <;> cases a
    all_goals first | exact h | exact fun j => ih j _ (h j)

theorem rename {e : Tm source n m} (h : NoStrict e) (ρ : Fin n → Fin l) (r : Fin m → Fin k) :
    NoStrict (SystemF.rename ρ r e) :=
  renamed e (δ := (fun _ => l,k)) ((fun _ => ρ),r) h

private def Substituted : ∀ {i}, Tree Σ₀.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => ∀ {v q} (σ : TwoLevel.Images Σ₀ u v)
      (s : Fin m → TwoLevel.Tm Σ₀ v q), (∀ j, NoStrict (s j)) → NoStrict t →
      NoStrict (TwoLevel.subst Σ₀ (s := .tm) (γ := (u,m)) (δ := (v,q)) (σ,s) t)

private theorem substituted {i} (e : Tree Σ₀.container i) : Substituted e := by
  induction e with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    intro v q σ s ok h
    rcases a with a | a
    · exact ok a
    change NoStrict (TwoLevel.subst Σ₀ _ (Σ₀.node a c))
    unfold TwoLevel.subst
    erw [Signature.Action.run_node]
    rcases a with a | a | a <;> cases a
    all_goals first | exact h | intro j; cases j
    all_goals first
      | exact ty _
      | refine ih true _ _ ?_ (h true)
      | refine ih false _ _ ?_ (h false)
      | refine ih () _ _ ?_ (h ())
    all_goals
      intro b
      cases b using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left]
        exact renamed (s i) _ (ok i)
      | right i =>
        simp only [Fin.addCases_right]
        exact fun j => nomatch j

theorem subst {e : Tm source n m} (h : NoStrict e) (σ : Fin n → Ty source l)
    {s : Fin m → Tm source l k} (ok : ∀ i, NoStrict (s i)) :
    NoStrict (SystemF.subst σ s e) :=
  substituted e (v := fun _ => l) (fun _ => σ) s ok h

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
