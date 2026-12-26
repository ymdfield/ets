import Languages.SystemF.Backtranslation.Heap.Birth

/-! Local heap and replay history. Each address's last store position points to a store to that
reference, and the term representation there matches the heap term. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {r n j : Nat} {P : Family I 0} {H : Heap 0}

structure History (A : Locations I) (P : Family I 0) (r n j : Nat) (H : Heap 0) where
  J : Nat → Nat
  owner : Nat → Nat
  path : Nat → List Nat
  birth : Nat → Nat
  last : Nat → Nat
  ready : I → Rep
  held : I → Rep
  pos : 0 < j
  active : r < n
  trace : ∀ a, Trace (ready a) (held a) J owner path (j-1)
  entry : ∀ {a y}, P a y → ∀ nil, Table (fun _ => 0) nil →
    ready a 1 [] .any (y ◃ newCell ◃ done ◃ (inc ◃ z) ◃ z ◃ nil)
  issued : ∀ i, 0 < birth i → i < H.1 ∧ birth i < j
  cell : ∀ i : Fin H.1,
    0 < last i ∧ last i < j ∧ J (last i) = 0 ∧ owner (last i) = birth i ∧
    ∃ X, Layout (Inside A r n (last i) J birth ready held) (H.2 i) X ∧
      ∀ a, held a (last i) = saved (last i) X a

namespace History
variable (h : History A P r n j H)

abbrev refs := Inside A r n j h.J h.birth h.ready h.held

def empty (A : Locations I) (P : Family I 0) (r : Nat) :
    History A P r (r+1) 1 ⟨0,Fin.elim0⟩ where
  J := fun _ => 0
  owner := id
  path := fun _ => []
  birth := fun _ => 0
  last := fun _ => 0
  ready := fun a _ W f d => W = [] ∧ f = .any ∧ ∃ y nil, P a y ∧ Table (fun _ => 0) nil ∧
    d = y ◃ newCell ◃ done ◃ (inc ◃ z) ◃ z ◃ nil
  held := fun _ _ => vacant
  pos := by decide
  active := Nat.lt_succ_self _
  trace := fun _ => Trace.empty _
  entry := fun t _ e => ⟨rfl,rfl,_,_,t,e,rfl⟩
  issued := by simp
  cell := fun i => nomatch i

def grow {m} (l : n ≤ m) : History A P r m j H := by
    refine { h with active := Nat.lt_of_lt_of_le h.active l, cell := ?_ }
    intro i
    obtain ⟨a,b,c,d,X,t,e⟩ := h.cell i
    refine ⟨a,b,c,d,X,t.mono ?_,e⟩
    rintro _ _ _ (p | ⟨a,b,c⟩)
    · exact .inl p
    · exact .inr ⟨a,Nat.lt_of_lt_of_le b l,c⟩

theorem main {a y} (v : P a y) :
    ∃ W : Marks, ∃ d log m, h.ready a j W .any d ∧ PrefixLog h.J j log ∧
      Numeral W.length m ∧ Cost j (WithFix.erase handler.val ◃ y) (runWith d log m z z unused) := by
  have result := (h.trace a).main_cost (h.entry v)
  rw [Nat.sub_add_cancel h.pos] at result
  exact result

theorem finish {Q} (a : Known A r) {x : Expr} (t : Layout h.refs x Q)
    (halt : ∀ {i W d}, h.ready i j W .any d →
      ∃ y pos addr tab, Q (i,W,.any) y ∧ Head d (done ◃ y ◃ pos ◃ addr ◃ tab)) :
    ∃ R, Layout (Retired A r n) x R ∧ ∀ {i y}, P i y →
      ∃ z, Cost j (WithFix.erase handler.val ◃ y) z ∧ R i z := by
  obtain ⟨R,lay,leave⟩ := t.leave a h.active
  refine ⟨R,lay,?_⟩
  intro i y v
  obtain ⟨W,d,log,m,rep,_,_,st⟩ := h.main v
  obtain ⟨z',pos,addr,tab,val,stop⟩ := halt rep
  have endStep := (done_spec z' pos addr tab log m z z unused).trans
    (choose_spec numeral_zero numeral_zero z' unused)
  rw [ite_eq_left rfl] at endStep
  exact ⟨_,st.append ((under_state stop log m z z unused).trans endStep),leave val⟩

private theorem oldCell {src b} {birth' : Nat → Nat} {after value} (i : Fin H.1)
    (same : ∀ k, k < H.1 → birth' k = h.birth k)
    (zero : ∀ k, 0 < h.birth k → birth' k = h.birth k) :
    0 < h.last i ∧ h.last i < j+1 ∧ record h.J j src (h.last i) = 0 ∧
    record h.owner j b (h.last i) = birth' i ∧
    ∃ X, Layout (Inside A r n (h.last i) (record h.J j src) birth'
        (appendAt h.ready (j+1) after) (appendAt h.held j value)) (H.2 i) X ∧
      ∀ a, appendAt h.held j value a (h.last i) = saved (h.last i) X a := by
  obtain ⟨a,l,c,d,X,t,e⟩ := h.cell i
  rw [record_prev _ _ l,record_prev _ _ l,same _ i.isLt]
  refine ⟨a,by omega,c,d,X,t.step (Nat.le_of_lt l) zero (Nat.le_refl _),?_⟩
  intro a; exact (record_prev _ _ l).trans (e a)

theorem bornAt {i} (eq : i = H.1) :
    ∀ k, 0 < h.birth k → record h.birth i j k = h.birth k :=
  fun k pos => record_prev _ _ (eq.symm ▸ (h.issued k pos).1)

variable {x : Expr} {X K : Family (Index I) 0}

def newRef (t : Layout h.refs x X)
    (tr : ∀ a, Trace (record (h.ready a) (j+1) (allocated j H.1 h.last K X a))
      (record (h.held a) j (saved j X a)) (record h.J j 0) (record h.owner j j)
        (record h.path j []) j) :
    History A P r n (j+1) ⟨H.1+1,snoc H.2 x⟩ where
  J := record h.J j 0
  owner := record h.owner j j
  path := record h.path j []
  birth := record h.birth H.1 j
  last := record h.last H.1 j
  ready := appendAt h.ready (j+1) (allocated j H.1 h.last K X)
  held := appendAt h.held j (saved j X)
  pos := Nat.zero_lt_succ _
  active := h.active
  trace := tr
  entry := by
    intro a y e nil u
    unfold appendAt
    rw [record_prev _ _ (Nat.succ_lt_succ h.pos)]
    exact h.entry e nil u
  issued := by
    intro i; unfold record; split
    · intro; subst i; exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩
    · exact fun e => ⟨Nat.lt_succ_of_lt (h.issued _ e).1,Nat.lt_succ_of_lt (h.issued _ e).2⟩
  cell := by
    intro i
    change Fin (H.1+1) at i
    cases i using Fin.lastCases with
    | last =>
      simp only [snoc_last,Fin.val_last,record_here]
      refine ⟨h.pos,Nat.lt_succ_self _,trivial,trivial,X,
        t.step (Nat.le_refl _) (h.bornAt rfl) (Nat.le_refl _),?_⟩
      exact fun _ => record_here _ _ _
    | cast i =>
      simp only [snoc_castSucc,Fin.val_castSucc,record_prev h.last j i.isLt]
      exact h.oldCell i (fun _ l => record_prev _ _ l) (h.bornAt rfl)

def write (i : Fin H.1) (p : List Nat) (after : I → At) (t : Layout h.refs x X)
    (tr : ∀ a, Trace (record (h.ready a) (j+1) (after a))
      (record (h.held a) j (saved j X a)) (record h.J j 0) (record h.owner j (h.birth i))
        (record h.path j p) j) :
    History A P r n (j+1) ⟨H.1,fun k => if k = i then x else H.2 k⟩ where
  J := record h.J j 0
  owner := record h.owner j (h.birth i)
  path := record h.path j p
  birth := h.birth
  last := record h.last i j
  ready := appendAt h.ready (j+1) after
  held := appendAt h.held j (saved j X)
  pos := Nat.zero_lt_succ _
  active := h.active
  trace := tr
  entry := by
    intro a y e nil u
    unfold appendAt
    rw [record_prev _ _ (Nat.succ_lt_succ h.pos)]
    exact h.entry e nil u
  issued := fun k e => ⟨(h.issued k e).1,Nat.lt_succ_of_lt (h.issued k e).2⟩
  cell := by
    intro k
    change Fin H.1 at k
    by_cases eq : k = i
    · subst k
      simp only [record_here]
      exact ⟨h.pos,Nat.lt_succ_self _,trivial,trivial,X,
        t.step (Nat.le_refl _) (fun _ _ => rfl) (Nat.le_refl _),fun _ => record_here _ _ _⟩
    · have e : record h.last i j k = h.last k := ite_eq_right (fun e => eq (Fin.ext e.symm))
      simp only [ite_eq_right eq,e]
      exact h.oldCell k (fun _ _ => rfl) (fun _ _ => rfl)

def read (i : Fin H.1) (p : List Nat) (after : I → At)
    (tr : ∀ a, Trace (record (h.ready a) (j+1) (after a)) (record (h.held a) j vacant)
      (record h.J j (h.last i)) (record h.owner j (h.birth i)) (record h.path j p) j) :
    History A P r n (j+1) H where
  J := record h.J j (h.last i)
  owner := record h.owner j (h.birth i)
  path := record h.path j p
  birth := h.birth
  last := h.last
  ready := appendAt h.ready (j+1) after
  held := appendAt h.held j (fun _ => vacant)
  pos := Nat.zero_lt_succ _
  active := h.active
  trace := tr
  entry := by
    intro a y e nil u
    unfold appendAt
    rw [record_prev _ _ (Nat.succ_lt_succ h.pos)]
    exact h.entry e nil u
  issued := fun k e => ⟨(h.issued k e).1,Nat.lt_succ_of_lt (h.issued k e).2⟩
  cell := fun k => h.oldCell k (fun _ _ => rfl) (fun _ _ => rfl)

theorem loaded (i : Fin H.1) :
    ∃ Q, (∀ after value, Layout (Inside A r n (j+1) (record h.J j (h.last i)) h.birth
      (appendAt h.ready (j+1) after) (appendAt h.held j value)) (H.2 i) Q) ∧
      ∀ {a W f y}, h.held a (h.last i) W f y →
        (f.through j).before (j+1) ∧ Q (a,W,f.through j) y ∧
        ∀ g, Focus.before j g → Q (a,W,g) y := by
  obtain ⟨_,lt,_,_,U,layout,e⟩ := h.cell i
  obtain ⟨Q,t,u⟩ := layout.read lt
  refine ⟨Q,?_,?_⟩
  · intro after value
    apply t.mono
    rintro s i U ((⟨T,e,rfl⟩ | ⟨eq,pos,p,C,o,ok,rfl⟩) | ⟨a,b,rfl⟩)
    · exact .inl (.inl ⟨T,e,rfl⟩)
    · exact .inl (.inr ⟨eq,pos,p,C,o,ok.shift (h.issued i pos).2,rfl⟩)
    · exact .inr ⟨a,b,rfl⟩
  intro a W f y v
  rw [e] at v
  exact ⟨Focus.through_before v.1 lt,u v.2 (.inl rfl),fun _ b => u v.2 (.inr b)⟩

end History
end Languages.SystemF.WithST.NoStrict.Replay
