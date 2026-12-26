import ExtensibleTypeSystem.Core.Safety
import ExtensibleTypeSystem.Libraries.Scoped

/-!
直和の各成分は一段の規則だけを担当する。前提の導出、帰納法の仮定、
フレームの穴での一歩はいずれも合成後の体系に関するもの。
-/
namespace ETS
namespace IC
variable {J : Type} {R X Y : IC J} {P : J → Prop}

/-- `X` の各規則について、全体系 `R` での前提の導出と帰納法の仮定を受け取る。 -/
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

/-- `X` の規則が最後に使われたこと。前提の導出は `X` に制限しない。 -/
def Last (R X : IC J) (j : J) := ∃ s : X.Shape j, ∀ p, Derives R (X.next s p)

theorem invert {foreign : J → Prop} {j : J}
    (ext : Cases (X.sum Y) Y (fun i => foreign i ∨ Last (X.sum Y) X i))
    (h : Derives (X.sum Y) j) (base : ¬ foreign j) : Last (X.sum Y) X j :=
  (Cases.derive (Cases.sum (fun _ s ps _ => Or.inr ⟨s, ps⟩) ext) h).resolve_left base

/-- 規則の前提は、合成した体系 R で導出する。 -/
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

/-- 項の最外構成子が拡張由来かどうか。子の構文には制約を課さない。 -/
def Tree.isExtra {C : Type} {B : Binding.Scopes C} {A E : Binding.Signature B} {s γ} :
    (A.sum E).Term s γ → Prop
  | .node (.inr (.inr _)) _ => True
  | .node (.inl _) _ | .node (.inr (.inl _)) _ => False

/-- 開始判断で観測する終了形と一歩。別の評価判断を含む言語でも同じ形で扱う。 -/
structure Evaluation (C : Type) where
  final : C → Prop
  step : C → C → Prop

abbrev Evaluation.start (L : Language) : Evaluation (L.dyn.Config L.start) :=
  ⟨L.dyn.Final L.start, L.dyn.Step L.start⟩

namespace Evaluation
variable {C A : Type} {D : Evaluation C} {use : C → A → C → A → Prop}
    {t u : C} {a b : A}

/-- `use` は型の合う消去操作を一つ施す関係。値の集合 `V` は消去後に
一歩進むか、再び `V` に属する。部分適用を値とする API もこの条件で扱える。 -/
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

/-- `L` に追加された評価判断も型保存の対象。 -/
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

/-- 型保存の前提に加え、進行性と健全性には `good` を課す。 -/
def progressGoal := ∀ g, wf g → good g → Progress (lang g)
def preservationGoal := ∀ g, wf g → Preservation (lang g)
def soundnessGoal := ∀ g, wf g → good g → Soundness (lang g)

theorem soundnessOf (prog : progressGoal lang wf good) (pres : preservationGoal lang wf) :
    soundnessGoal lang wf good := fun g w a => soundness_of _ (prog g w a) (pres g w)
end Family
end Guarantees
end ETS
