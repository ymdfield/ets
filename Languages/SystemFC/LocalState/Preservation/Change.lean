import Languages.SystemFC.LocalState.Preservation.ExecRoot

/-! Outer frames of paper proof §6. Only region exit changes issued names, but the exiting region
is absent from the outer context. In execution judgments include the suspended store in the
context as well. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n j r : Nat} {Γ : Env ops n 0 0}
  {Δ : Env ops j 0 0} {w v : World ops}

inductive Change (w : World ops) (Γ : Env ops n 0 0) : World ops → Prop where
  | keep {v : World ops} :
      (∀ {d i} {x : Tree (SystemFC.ops ⊕ₛ ops).container i}, d ≤ n → plain w d x → plain v d x) →
      Change w Γ v
  | finish {j k r : Nat} {ks : Fin j → Kind} {ts : Fin k → Ty ops j} :
      w[r]? = some .live → unused Γ r → Change w Γ (World.finish w r ks ts)

theorem Change.same : Change w Γ w := .keep fun _ => id

theorem Change.outer (c : Change w Γ v) (le : j ≤ n) (inc : Includes Δ Γ) :
    Change w Δ v := by
  cases c with
  | keep h => exact .keep (fun l => h (Nat.le_trans l le))
  | finish h f => exact .finish h (inc _ f)

theorem Change.ty (c : Change w Γ v) {A k} (t : Holds g (.kind Γ A k)) (p : plain w n A) :
    plain v n A := by
  cases c with
  | keep h => exact h (Nat.le_refl _) p
  | @finish _ _ r ks ts h f =>
    have b := finishStatic (x := A) (ks := ks) (ts := ts) h (fun x => x) p
    rwa [retireFixed r t f] at b

theorem Change.co (c : Change w Γ v) {q role A B} (t : Holds g (.coEq Γ q role A B))
    (p : plain w n q) : plain v n q := by
  cases c with
  | keep h => exact h (Nat.le_refl _) p
  | @finish _ _ r ks ts h f =>
    have b := finishStatic (x := q) (ks := ks) (ts := ts) h (fun x => x) p
    rwa [retireCoFixed t f] at b

theorem Change.term (c : Change w Γ v) (wf : PreservationReq g) {x A}
    (t : Holds g (.has Γ x A)) (p : plain w n x) : plain v n x := by
  cases c with
  | keep h => exact h (Nat.le_refl _) p
  | finish h f => exact finishOuter wf h f t (Nat.le_refl _) p

theorem Change.branch (c : Change w Γ v) (wf : PreservationReq g) {a b l m}
    {s : KDecl ops a b l m} {args : Fin a → Ty ops n} {x A}
    (t : Holds g (.has (branchEnv Γ s args) x A)) (p : plain w n x) : plain v n x := by
  cases c with
  | keep h => exact h (Nat.le_refl _) p
  | finish h f =>
    refine finishOuter wf h ?_ t (Nat.le_add_right ..) p
    intro _ _ m
    obtain ⟨_,mem,_⟩ := storeBlock.mp m
    exact f _ _ mem

theorem Change.waiting {h : Heap ops n 0 0} (c : Change w (extendStore Γ r h.2.1) v)
    (wf : PreservationReq g) (heap : HeapTyped g Γ r h) (u : Waiting w r h) :
    Waiting v r h := by
  constructor
  · cases c with
    | keep f => exact f (x := region (E := ops) (n := n) (.live r)) (Nat.le_refl n) u.1
    | finish _ f => exact finishLive.mpr ⟨(unusedStore.mp f).1.symm,u.1⟩
  intro i
  exact ⟨c.ty (termRegular wf (heap.2.2 i)) (u.2 i).1,c.term wf (heap.2.2 i) (u.2 i).2⟩

def EvalResult (g : WithPrelude source) (Γ : Env ops n 0 0) (w v : World ops)
    (y : Tm ops n 0 0) (T : Ty ops n) :=
  Change w Γ v ∧ EvalStack g v Γ y ∧ Holds g (.has Γ y T)

def ExecResult (g : WithPrelude source) (Γ : Env ops n 0 0) (r : Nat) (w v : World ops)
    (h : Heap ops n 0 0) (z : State ops n 0 0) (T : Ty ops n) :=
  Change w (extendStore Γ r h.2.1) v ∧ ExecStack g v Γ r z ∧
  HeapTyped g Γ r z.1 ∧ Stores (extendStore Γ r h.2.1) (extendStore Γ r z.1.2.1) tvar ∧
  Holds g (.has (extendStore Γ r z.1.2.1) z.2 T)

end Languages.SystemFC.WithST
