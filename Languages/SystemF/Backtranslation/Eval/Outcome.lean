import Languages.SystemF.Backtranslation.Heap.Cells
import Languages.SystemF.Backtranslation.Primitives

/-! Values returned by ordinary evaluation. Comparisons must agree on the branch; internal
operations must agree on reads and writes when given a continuation. Only `plain` can be
applied again in function position. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "E" => WithFix.erase
variable {I : Type} {A : Locations I} {P Q : Family I 0}

def putBack (r i : Nat) (x : Expr) :=
  bindM (setRef (loc r i) x) (Untyped.lam (op .pure ◃ op .unitVal))

def Leads (P Q : Family I 0) := ∀ {a y}, P a y → Reaches (Q a) y
def Advances (P Q : Family I 0) := ∀ {a y}, P a y → ∃ u, More y u ∧ Q a u

theorem Advances.leads (t : Advances P Q) : Leads P Q := by
  intro a y h; obtain ⟨u,s,v⟩ := t h; exact ⟨u,s.steps,v⟩

inductive Outcome (A : Locations I) (x : Expr) (P : Family I 0) : Expr → Prop where
  | plain {v Q} : Layout A v Q → Leads P Q →
      (Demand.value x = false → Advances P Q) → Outcome A x P v
  | bool {b} : (∀ {a y}, P a y → Choice b y) → Outcome A x P (op (.boolVal b))
  | read {r i R} : Layout A (loc r i) R →
      (∀ {a y}, P a y → ∃ t, R a t ∧ ∀ addr rd wr, Fields t addr rd wr →
        ∀ k, Head (y ◃ newCell ◃ k) (rd ◃ k)) → Outcome A x P (getRef (loc r i))
  | write {r i R u U} : Layout A (loc r i) R → Layout A u U →
      (∀ {a y}, P a y → ∃ t z, R a t ∧ U a z ∧ ∀ addr rd wr, Fields t addr rd wr →
        ∀ k, Head (y ◃ newCell ◃ k) (wr ◃ z ◃ (k ◃ E WithFix.identity))) →
      Outcome A x P (putBack r i u)

variable {R : Family I 0} {x y v f : Expr} {n m l k r i : Nat}
theorem Outcome.mono {B : Locations I} (h : Outcome A x P v)
    (ext : ∀ {r i U}, A r i U → B r i U) : Outcome B x P v := by
  cases h with
  | plain t u w => exact .plain (t.mono ext) u w
  | bool t => exact .bool t
  | read t u => exact .read (t.mono ext) u
  | write t u w => exact .write (t.mono ext) (u.mono ext) w

theorem Outcome.before (e : Advances P Q) (h : Outcome A y Q v) : Outcome A x P v := by
  cases h with
  | @plain _ T t u _ =>
    have adv : Advances P T := by
      intro a y h
      obtain ⟨_,s,b⟩ := e h
      obtain ⟨_,l,c⟩ := u b
      exact ⟨_,s.after l,c⟩
    exact .plain t adv.leads (fun _ => adv)
  | bool t =>
    apply Outcome.bool
    intro a y h; obtain ⟨_,s,b⟩ := e.leads h
    exact Choice.before s (t b)
  | read t u =>
    apply Outcome.read t
    intro a y h; obtain ⟨_,s,b⟩ := e.leads h
    obtain ⟨_,c,d⟩ := u b
    exact ⟨_,c,fun i r w g k => (arg (arg s _) k).trans (d i r w g k)⟩
  | write t u w =>
    apply Outcome.write t u
    intro a y h; obtain ⟨_,s,b⟩ := e.leads h
    obtain ⟨_,_,c,d,q⟩ := w b
    exact ⟨_,_,c,d,fun i r w g k => (arg (arg s _) k).trans (q i r w g k)⟩

theorem Layout.address (h : Layout A (ST.Erased.loc r i) R) (known : Known A n) {a y}
    (t : R a y) : Address i y := by
  cases h with
  | loc e =>
    obtain ⟨_,v,rfl⟩ := t
    rw [lift_zero]; exact (known e).2 v

theorem Outcome.location (h : Outcome A x P (loc r i)) :
    ∃ R, Layout A (loc r i) R ∧ Leads P R := by
  cases h with
  | plain t u _ => exact ⟨_,t,u⟩

theorem Outcome.unit (h : Outcome A x P (op .unitVal)) {a y} (t : P a y) :
    Head y (E WithFix.identity) := by
  cases h with
  | plain b u _ =>
    cases b
    obtain ⟨_,s,rfl⟩ := u t
    rw [lift_zero] at s; exact s

theorem Outcome.choice {b} (h : Outcome A x P (op (.boolVal b))) {a y} (t : P a y) :
    Choice b y := by
  cases h with
  | plain v u _ =>
    cases v
    obtain ⟨_,s,rfl⟩ := u t
    rw [lift_zero] at s; exact Choice.before s (bool_action b)
  | bool u => exact u t

def Match (k : Nat) (A : Locations I) (n : Nat) (x : Expr) (P : Family I 0) :=
  (Far .eval k (n,x) ∧ ∀ {a y}, P a y → Long k y) ∨
  ∃ m v, n ≤ m ∧ WithST.dyn.Steps .eval (n,x) (m,v) ∧ Demand.value v = true ∧
    Outcome (Retired A n m) x P v

def Evaluates (k : Nat) := ∀ {I : Type} {A : Locations I} {n x P},
  Known A n → Safe .eval (n,x) → Layout A x P → Match k A n x P

def Smaller (k size : Nat) := ∀ {I : Type} {A : Locations I} {n x P},
  Known A n → Safe .eval (n,x) → Layout A x P → Demand.size x < size → Match k A n x P

theorem Retired.extend {s i U} (h : A s i U) : Retired A n m s i U := .inl h

theorem Retired.merge {s i U} (le : n ≤ m) (lt : m ≤ l)
    (h : Retired (Retired A n m) m l s i U) : Retired A n l s i U := by
  rcases h with (e | ⟨a,b,c⟩) | ⟨a,b,c⟩
  · exact .inl e
  · exact .inr ⟨a,by omega,c⟩
  · exact .inr ⟨by omega,b,c⟩

theorem Match.next (ih : Evaluates k) (known : Known A n) (safe : Safe .eval (n,x))
    (le : n ≤ m) (s : Plus .eval (n,x) (m,y)) (t : Layout (Retired A n m) y Q)
    (adv : Advances P Q) : Match (k+1) A n x P := by
  rcases ih (known.retired le) (safe.after s.steps) t with ⟨u,w⟩ | ⟨l,z,lt,v,b,h⟩
  · refine .inl ⟨s.far u,?_⟩
    intro a q p; obtain ⟨_,e,g⟩ := adv p; exact e.far (w g)
  exact .inr ⟨l,z,Nat.le_trans le lt,s.steps.trans v,b,
    (h.mono (Retired.merge le lt)).before adv⟩

theorem Layout.unapp (h : Layout A (f ◃ x) P) :
    ∃ F X, Layout A f F ∧ Layout A x X ∧ P = applied F X := by
  generalize e : f ◃ x = z at h
  cases h with
  | app a b =>
    obtain ⟨rfl,rfl⟩ := Demand.Form.app.inj (congrArg Demand.form e)
    exact ⟨_,_,a,b,rfl⟩
  | var i => exact Fin.elim0 i
  | _ => cases e

theorem Layout.unop {p} (h : Layout A (op p) P) :
    ∃ ok, P = exactTerm (lift 0 (E (translation p ok).val)) := by
  cases h with
  | prim _ ok => exact ⟨ok,rfl⟩

end Languages.SystemF.WithST.NoStrict.Replay
