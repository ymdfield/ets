import Languages.SystemF.Safety.Fix
import Languages.SystemF.Safety.Progress

/-! §3 observes convergence of closed terms. Contexts are public terms with one free variable and
unrestricted occurrence count and binder depth. Distinguish them from evaluation contexts
`Ctx` after type erasure. -/
namespace Languages.SystemF
open ETS ETS.Binding ST.Erased

namespace WithFix
abbrev U : Ty Fix.ops 0 := all (arr (tvar 0) (tvar 0))

def Contextual (A : Ty Fix.ops 0) (e f : Closed Fix.ops) :=
  ∀ C : Tm Fix.ops 0 1, parts.Has (fun _ => A) C U →
    (WithFix.dyn.Converges () (subst tvar (fun _ => e) C) ↔
     WithFix.dyn.Converges () (subst tvar (fun _ => f) C))
end WithFix

namespace WithST

/-- Move a closed term under a term variable binder. Subsequent substitution for outer variables
leaves it unchanged. -/
abbrev lift (m : Nat) (x : Expr) : Term m := Untyped.subst Fin.elim0 x

theorem lift_zero (x : Expr) : lift 0 x = x := by
  have e : (Fin.elim0 : Fin 0 → Term 0) = Untyped.var := funext fun i => nomatch i
  unfold lift; rw [e]; exact TwoLevel.subst_id (Untyped.ops ⊕ₛ target) x

theorem sub_lift {m k} (σ : Fin m → Term k) (x : Expr) :
    Untyped.subst σ (lift m x) = lift k x := by
  unfold lift; rw [Untyped.subst_subst]
  exact congrArg (fun f : Fin 0 → Term k => Untyped.subst f x) (funext fun i => nomatch i)

theorem sub_fix {m k} (σ : Fin m → Term k) : Untyped.subst σ Fix.erased = Fix.erased := by
  apply congrArg (Tree.node _); funext j; cases j

theorem source_iff {j} : Derives WithST.staticRules (.source j) ↔ Derives publicParts.rules j := by
  refine ⟨public_derivation,?_⟩
  intro h
  induction h with
  | apply s _ ih => exact .apply (.inr (.inl ⟨_,s,rfl⟩)) ih

theorem compile_subst {n m p q} (σ : Fin n → Ty source p) (s : Fin m → Tm source p q)
    (t : Tm source n m) :
    compile (subst σ s t) = Untyped.subst (compile ∘ s) (compile t) := by
  have h := TwoLevel.extendRight_subst ST.Runtime.ops (s := .tm)
    (γ := (fun _ => n,m)) (δ := (fun _ => p,q)) ((fun _ => σ),s) t
  unfold compile
  erw [h]
  exact erase_subst (Signature.extendRight ST.Runtime.ops ∘ σ)
    (Signature.extendRight ST.Runtime.ops ∘ s) (Signature.extendRight ST.Runtime.ops t)

def Converges (n : Nat) (x : Expr) := WithST.dyn.Converges .eval (n,x)

theorem converges_iff {n m : Nat} {x y : Expr} (s : WithST.dyn.Steps .eval (n,x) (m,y)) :
    Converges n x ↔ Converges m y :=
  s.converges_iff step_unique (fun v t =>
    Demand.halt_of_ready (i := .eval) (Demand.final_value v) ⟨_,t⟩)

def Contextual (A : Ty source 0) (e f : Closed source) :=
  ∀ C : Tm source 0 1, publicParts.Has (fun _ => A) C ST.unitTy →
    (Converges 0 (Untyped.subst (fun _ => compile e) (compile C)) ↔
     Converges 0 (Untyped.subst (fun _ => compile f) (compile C)))

theorem contextual_iff {A e f} : Contextual A e f ↔
    ∀ C : Tm source 0 1, Derives WithST.staticRules (.source (.has (fun _ => A) C ST.unitTy)) →
      (Converges 0 (compile (subst tvar (fun _ => e) C)) ↔
       Converges 0 (compile (subst tvar (fun _ => f) C))) := by
  simp only [source_iff,compile_subst]
  rfl

theorem in_context {A e} {C : Tm source 0 1} (he : Typed e A)
    (hc : publicParts.Has (fun _ => A) C ST.unitTy) :
    OK WithST .eval (0,Untyped.subst (fun _ => compile e) (compile C)) ST.unitTy := by
  let u := Signature.extendRight ST.Runtime.ops e
  have tu := annotate he
  rw [show (Signature.extendRight ST.Runtime.ops ∘ Fin.elim0 : Env WithST.ops 0 0) =
    Fin.elim0 from funext fun i => nomatch i] at tu
  have t := substitute (Ξ := Fin.elim0) tvar (fun _ => u)
    (fun _ => by rw [typingParts.subst_id]; exact tu) (annotate (source_iff.mpr hc))
  rw [typingParts.subst_id] at t
  refine eval_ok.mpr ⟨issued.subst (issued.compile C) (fun _ => issued.compile e),_,?_,t⟩
  exact erase_subst _ _ _

local notation "ι" => Signature.extendRight ST.ops

theorem embed_has {n m} {Γ : Env Fix.ops n m} {e A} (h : WithFix.parts.Has Γ e A) :
    publicParts.Has (ι ∘ Γ) (ι e) (ι A) := by
  refine WithFix.parts.extend_has ST.ops publicParts.extra ?_ h
  rintro _ ⟨n,m,Γ,⟨rfl⟩⟩ _ _
  have fix : ι (Fix.fix (E := Fix.ops) (n := n) (m := m)) = Fix.fix := by
    apply congrArg (Tree.node _); funext j; cases j
  have ty : ι (Fix.scheme (E := Fix.ops) (n := n)) = Fix.scheme := by
    change all (ι (arr _ _)) = _
    simp only [Parts.extend_arr,tvar,TwoLevel.tvar,Signature.extendRight_var]; rfl
  dsimp only
  erw [fix,ty]
  exact .apply (.inr (.inl ⟨n,m,_,⟨rfl⟩⟩)) (fun j => nomatch j)

theorem embed_typed {e A} (h : OK WithFix () e A) : Typed (ι e) (ι A) := by
  have t := embed_has h
  rw [show ι ∘ (Fin.elim0 : Env Fix.ops 0 0) = Fin.elim0 from funext fun i => nomatch i] at t
  exact source_iff.mpr t

/-- §3, Theorem 3. Each language determines its own evaluation and observation type. -/
def ContextualPreservation :=
  ∀ (A : Ty Fix.ops 0) (e f : Closed Fix.ops),
    OK WithFix () e A → OK WithFix () f A → WithFix.Contextual A e f →
    Contextual (ι A) (ι e) (ι f)

/-- §3, Corollary 4. Restrict only the type; allow all public APIs inside the term. -/
def OldDefinability :=
  ∀ (A : Ty Fix.ops 0) (p : Closed source), Typed p (ι A) →
    ∃ q : Closed Fix.ops, OK WithFix () q A ∧ Contextual (ι A) p (ι q)

end WithST
end Languages.SystemF
