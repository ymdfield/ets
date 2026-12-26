import ExtensibleTypeSystem.Core.Safety
import ExtensibleTypeSystem.Libraries.Scoped

/-!
Each summand supplies only one layer of rules. Premise derivations, induction hypotheses and
steps in frame holes all refer to the composed system.
-/
namespace ETS
namespace IC
variable {J : Type} {R X Y : IC J} {P : J → Prop}

/-- For each rule of `X`, take premise derivations in the full system `R` and the induction
hypotheses. -/
def Cases (R X : IC J) (P : J → Prop) : Prop :=
  ∀ ⦃j⦄ (s : X.Shape j), (∀ p, Derives R (X.next s p)) →
    (∀ p, P (X.next s p)) → P j

theorem Cases.sum (left : Cases R X P) (right : Cases R Y P) : Cases R (X.sum Y) P := by
  rintro j (s | s)
  · exact left s
  · exact right s

theorem Cases.empty : Cases R (IC.empty J) P := fun _ s => nomatch s

theorem Cases.derive (cases : Cases R R P) {j} (h : Derives R j) : P j := by
  induction h with
  | apply s ps ih => exact cases s ps ih

/-- The last rule belongs to `X`. Derivations of its premises need not be confined to `X`. -/
def Last (R X : IC J) (j : J) := ∃ s : X.Shape j, ∀ p, Derives R (X.next s p)

theorem invert {foreign : J → Prop} {j : J}
    (ext : Cases (X.sum Y) Y (fun i => foreign i ∨ Last (X.sum Y) X i))
    (h : Derives (X.sum Y) j) (base : ¬ foreign j) : Last (X.sum Y) X j :=
  (Cases.derive (Cases.sum (fun _ s ps _ => Or.inr ⟨s, ps⟩) ext) h).resolve_left base

/-- Derive rule premises in the composed system R. -/
theorem last_inferFrom {ps : List J} {i j : J} :
    Last R (inferFrom ps i) j ↔ i = j ∧ ∀ p : Fin ps.length, Derives R (ps.get p) := by
  constructor
  · rintro ⟨⟨h⟩, hs⟩; exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩; exact ⟨⟨h⟩, hs⟩

def Layer.runSum {I : Type} {A E : IC I} {M : I → I → Type}
    (base : Layer A (A.sum E) M) (extra : Layer E (A.sum E) M)
    {i j} (f : M i j) (t : Tree (A.sum E) i) : Tree (A.sum E) j :=
  Layer.run (Layer.sum base extra) f t
end IC

/-- Whether the outermost term constructor comes from the extension. Child syntax is unrestricted. -/
def Tree.isExtra {C : Type} {B : Binding.Scopes C} {A E : Binding.Signature B} {s γ} :
    (A.sum E).Term s γ → Prop
  | .node (.inr (.inr _)) _ => True
  | .node (.inl _) _ | .node (.inr (.inl _)) _ => False

/-- Final forms and steps observed at the initial judgment, uniformly for languages with other
evaluation judgments as well. -/
structure Evaluation (C : Type) where
  final : C → Prop
  step : C → C → Prop

abbrev Evaluation.start (L : Language) : Evaluation (L.dyn.Config L.start) :=
  ⟨L.dyn.Final L.start, L.dyn.Step L.start⟩

namespace Evaluation
variable {C A : Type} {D : Evaluation C} {use : C → A → C → A → Prop}
    {t u : C} {a b : A}

/-- `use` applies one type-compatible eliminator. After elimination, a value in `V` can step or
again belongs to `V`. This also covers APIs where partial applications are values. -/
def Ready (D : Evaluation C) (use : C → A → C → A → Prop) (t : C) (a : A) :=
  (∃ V : C → A → Prop, V t a ∧ ∀ x T, V x T →
    D.final x ∧ ∀ y U, use x T y U → V y U ∨ ∃ d, D.step y d) ∨ ∃ d, D.step t d

theorem Ready.value (final : D.final t) (reduce : ∀ y U, use t a y U → ∃ d, D.step y d) :
    D.Ready use t a := by
  refine .inl ⟨fun x T => x = t ∧ T = a, ⟨rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨final, fun y U h => .inr (reduce y U h)⟩

theorem Ready.eliminate (h : D.Ready use t a) (op : use t a u b)
    (lift : ∀ d, D.step t d → ∃ v, D.step u v) : D.Ready use u b := by
  rcases h with ⟨V, ht, closed⟩ | ⟨d, step⟩
  · rcases (closed t a ht).2 u b op with hu | step
    · exact .inl ⟨V, hu, closed⟩
    · exact .inr step
  · exact .inr (lift d step)

theorem Ready.progress (h : D.Ready use t a) : D.final t ∨ ∃ d, D.step t d := by
  rcases h with ⟨_, ht, closed⟩ | step
  · exact .inl (closed t a ht).1
  · exact .inr step
end Evaluation

namespace Guarantees
variable {L : Language}

def Preserves (L : Language) (i : L.dyn.Mode) (c d : L.dyn.Config i) :=
  ∀ a, OK L i c a → OK L i d a

def Roots (L : Language) (root : ∀ i, L.dyn.Config i → L.dyn.Config i → Prop) :=
  ∀ ⦃i c d⦄, root i c d → Preserves L i c d

def Frames (L : Language) {F : L.dyn.Mode → L.dyn.Mode → Type}
    (fill : ∀ {i j}, F i j → L.dyn.Config i → L.dyn.Config j) :=
  ∀ ⦃i j⦄ (f : F i j) {c d}, L.dyn.Step i c d → Preserves L i c d →
    Preserves L j (fill f c) (fill f d)

theorem Roots.combine {r s} (left : Roots L r) (right : Roots L s) :
    Roots L (fun i x y => r i x y ∨ s i x y) :=
  fun {_ _ _} h => h.elim (fun a => left a) (fun b => right b)

theorem Frames.combine {F G : L.dyn.Mode → L.dyn.Mode → Type}
    {f : ∀ {i j}, F i j → L.dyn.Config i → L.dyn.Config j}
    {g : ∀ {i j}, G i j → L.dyn.Config i → L.dyn.Config j}
    (left : Frames L f) (right : Frames L g) :
    Frames L (F := fun i j => F i j ⊕ G i j) (fun {_ _} => Sum.elim f g) := by
  rintro i j (a | b)
  · exact left a
  · exact right b

/-- Preservation also covers evaluation judgments added to `L`. -/
theorem compose (prog : Progress L) (roots : Roots L L.dyn.root)
    (frames : Frames L (F := L.dyn.Frame) L.dyn.fill) : Progress L ∧ Preservation L := by
  refine ⟨prog, ?_⟩
  intro i c d a ok step
  suffices Preserves L i c d from this a ok
  clear ok a
  induction step with
  | root r => exact roots r
  | under f step ih => exact frames f step ih
section Family
variable {G : Type u} (lang : G → Language) (wf good : G → Prop)

/-- Progress and soundness require `good` in addition to the preservation hypotheses. -/
def progressGoal := ∀ g, wf g → good g → Progress (lang g)
def preservationGoal := ∀ g, wf g → Preservation (lang g)
def soundnessGoal := ∀ g, wf g → good g → Soundness (lang g)

theorem soundnessOf (prog : progressGoal lang wf good) (pres : preservationGoal lang wf) :
    soundnessGoal lang wf good := fun g w a => soundness_of _ (prog g w a) (pres g w)
end Family
end Guarantees
end ETS
