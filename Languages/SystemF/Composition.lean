import Languages.SystemF.API.ST.Dynamics

/-! System F + fix + ST. Source typing uses System F and API rules. The initial judgment erases a
public term once, then evaluates erased terms. Runtime typing uses a witness term with type
annotations and local store types restored. -/
namespace Languages.SystemF
open ETS ETS.Binding

namespace ST.Erased

inductive Judgment where
  | source (j : SystemF.Judgment WithST.source)
  | annotated (j : SystemF.Judgment WithST.ops)
  | running (next : Nat) (e : Expr) (A : Ty WithST.ops 0)
  | execution (next : Nat) (storeAndBody : Expr) (B : Ty WithST.ops 1)

abbrev Spec : Mode → Type
  | .start | .eval => Ty WithST.source 0
  | .exec _ => Ty WithST.source 1

/-- Require the public term itself to have the type before erasure. After erasure require an
annotated term of the same type erasing to the current term. -/
def rules : IC Judgment :=
  let publicRules := (host WithST.source).rules ⊕ᵢ Fix.component.rules ⊕ᵢ primitives
  let internalRules := (host WithST.ops).rules ⊕ᵢ Fix.component.rules ⊕ᵢ primitives ⊕ᵢ runtime
  publicRules.map Judgment.source ⊕ᵢ internalRules.map Judgment.annotated ⊕ᵢ
    (⋃ᵢ next : Nat, ⋃ᵢ e : Closed WithST.ops, ⋃ᵢ A : Ty WithST.ops 0,
      ⋃ᵢ _ok : PLift (issued next (erase e)),
        [.annotated (.has Fin.elim0 e A)] ─── .running next (erase e) A) ⊕ᵢ
    (⋃ᵢ next : Nat, ⋃ᵢ r : Nat, ⋃ᵢ k : Nat, ⋃ᵢ D : Runtime.Scope,
      ⋃ᵢ W : StoreTy WithST.ops 0 (D.active r k),
      ⋃ᵢ h : Fin k → Runtime.Body WithST.ops 0 0 (D.active r k),
      ⋃ᵢ e : Runtime.Body WithST.ops 0 0 (D.active r k),
      ⋃ᵢ B : Ty WithST.ops 1,
        let z := erase (Runtime.run (n := 0) (m := 0) r k D h e)
        let result := renameTy (fun _ => Fin.natAdd 0 (0 : Fin (D.regions+1))) B
        let ps := storePremises (n := 0) (m := 0) Fin.elim0 r k D W h e result
        ⋃ᵢ _ok : PLift (issued next z),
          IC.inferEach ⟨ps.1,Judgment.annotated ∘ ps.2⟩ (.execution next z B))

/-- `exec r` fixes the result type under one state variable. Outside `runST` fix a result type
with no type variables. -/
def typingJudgment : ∀ i, Config i → Spec i → Judgment
  | .start, .inl e, A => .source (.has Fin.elim0 e A)
  | .start, .inr (n,e), A => .running n e (Signature.extendRight Runtime.ops A)
  | .eval, (n,e), A => .running n e (Signature.extendRight Runtime.ops A)
  | .exec r, (n,h,e), A => .execution n (run r h e) (Signature.extendRight Runtime.ops A)

def component : Fragment Judgment Config where
  rules := rules
  values _ := finalRules
  Frame _ _ := Frame
  fill _ _ := fill
  root _ v _ _ := Root v

def assemble (extra : Untyped.Component target Nat Judgment) : Language :=
  let a := Untyped.host target ⊕ₗ extra
  let common : Fragment Judgment Config :=
    Fragment.embed (C := Untyped.Config target Nat) (fun _ => Mode.eval) (fun _ => rfl)
      a.rules a.values a.Frame a.fill (fun h v F act _ => a.root h v F act)
  (common ⊕ₗ component).language (T := Spec) .start typingJudgment
end ST.Erased

def WithST := ST.Erased.assemble Fix.erasedComponent

namespace WithST
def initial (e : Closed source) : ST.Erased.Config .start := .inl e

def Typed (e : Closed source) (A : Ty source 0) : Prop :=
  OK WithST WithST.start (initial e) A
end WithST
end Languages.SystemF
