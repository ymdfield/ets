import Languages.SystemF.Backtranslation.Replay.Execution

/-! Extend one region's history one operation at a time. Use `ready j` immediately before
operation `j` and `ready (j+1)` immediately after. Add subsequent positions without changing
earlier restart points. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app

def record {α : Type} (a : Nat → α) (j : Nat) (x : α) (k : Nat) :=
  if j = k then x else a k

theorem record_here {α} (a : Nat → α) (j x) : record a j x j = x := ite_eq_left rfl

theorem record_prev {α} {j k} (a : Nat → α) (x) (l : k < j) : record a j x k = a k :=
  ite_eq_right (by omega)

def Stable (A : At) := ∀ {W f x}, A W f x → ∀ {V}, W <+: V → A V f x

variable {ready held : Rep} {J owner : Nat → Nat} {path : Nat → List Nat}
  {l j : Nat} {after value : At}

theorem Trace.empty (entry : At) :
    Trace (fun _ => entry) (fun _ _ _ _ => False) (fun _ => 0) id (fun _ => []) 0 where
  source := by intros; omega
  origin := fun _ _ e => (e rfl).elim
  weaken := fun h => h.elim
  advance := by intros; omega
  target := fun _ e => (e rfl).elim

theorem Trace.bounds (tr : Trace ready held J owner path l) (le : j ≤ l) :
    J j ≤ j ∧ owner j ≤ j := by
  constructor
  · by_cases p : 0 < J j
    · exact Nat.le_of_lt (tr.source j le p).1
    · omega
  · by_cases e : j = owner j
    · omega
    · exact Nat.le_of_lt (tr.origin j le e).2.after

theorem Trace.extend (tr : Trace ready held J owner path l)
    (atPos : j = l+1) (src birth : Nat) (p : List Nat)
    (source : 0 < src → src < j ∧ J src = 0 ∧ owner src = birth ∧ j ≠ birth)
    (origin : j ≠ birth → 0 < birth ∧ Origin J birth p j)
    (stable : Stable value)
    (step : ∀ {W f d}, ready j W f d →
      (∀ log n t u fail target, Numeral target t → j ≠ target →
        Advance after (record ready (j+1) after (birth+1)) (held src) value src birth
          j W f d log n t u fail) ∧
      (j ≠ birth → Hit after (held src) value src birth j p W f d)) :
    Trace (record ready (j+1) after) (record held j value) (record J j src)
      (record owner j birth) (record path j p) j := by
  have lt : src < j := by
    by_cases h : 0 < src
    · exact (source h).1
    · omega
  constructor
  · intro r le
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · rw [record_here,record_here,record_prev _ _ lt,record_prev _ _ lt]
      exact source
    · have b := (tr.bounds (j := r) (by omega)).1
      rw [record_prev _ _ h,record_prev _ _ h,record_prev _ _ (show J r < j by omega),
        record_prev _ _ (show J r < j by omega)]
      exact tr.source _ (by omega)
  · intro r le
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · rw [record_here,record_here]
      intro ne
      exact ⟨(origin ne).1,(origin ne).2.stable fun _ a => (record_prev _ _ a).symm⟩
    · rw [record_prev _ _ h,record_prev _ _ h]
      intro ne
      obtain ⟨a,b⟩ := tr.origin r (by omega) ne
      exact ⟨a,b.stable fun _ u => (record_prev _ _ (by omega)).symm⟩
  · intro r W f x
    unfold record
    split
    · exact fun h _ e => stable h e
    · exact fun h _ e => tr.weaken h e
  · intro r W f d pos le rep log n t u fail target num ne
    rw [record_prev _ _ (show r < j+1 by omega)] at rep
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · rw [record_here,record_here,record_here,record_here,record_prev _ _ lt]
      exact (step rep).1 log n t u fail target num ne
    · obtain ⟨a,b⟩ := tr.bounds (j := r) (by omega)
      rw [record_prev _ _ h,record_prev _ _ h,record_prev _ _ h,
        record_prev _ _ (show r+1 < j+1 by omega),record_prev _ _ (show owner r+1 < j+1 by omega),
        record_prev _ _ (show J r < j by omega)]
      exact tr.advance pos (by omega) rep log n t u fail target num ne
  · intro r W f d le ne rep
    rw [record_prev _ _ (show r < j+1 by omega)] at rep
    rcases Nat.eq_or_lt_of_le le with rfl | h
    · rw [record_here] at ne
      rw [record_here,record_here,record_here,record_here,record_here,record_prev _ _ lt]
      exact (step rep).2 ne
    · have a := (tr.bounds (j := r) (by omega)).1
      rw [record_prev _ _ h] at ne
      rw [record_prev _ _ h,record_prev _ _ h,record_prev _ _ h,record_prev _ _ h,
        record_prev _ _ (show r+1 < j+1 by omega),record_prev _ _ (show J r < j by omega)]
      exact tr.target (by omega) ne rep

theorem under_state {a b} (h : Head a b) (log n t u fail : Expr) :
    Head (runWith a log n t u fail) (runWith b log n t u fail) :=
  arg (arg (arg (arg (arg h log) n) t) u) fail

theorem Trace.allocate (tr : Trace ready held J owner path l) (atPos : j = l+1)
    (stable : Stable value)
    (step : ∀ {W f d}, ready j W f d → ∃ x k pos i last, Numeral j pos ∧ value W f x ∧
      Head d (newCell ◃ x ◃ k ◃ pos ◃ i ◃ last) ∧
      Seed after j W (start ◃ x ◃ k ◃ pos ◃ i ◃ last) ∧
      after W f (start ◃ x ◃ k ◃ pos ◃ i ◃ last ◃ z ◃ unused ◃ unused)) :
    Trace (record ready (j+1) after) (record held j value) (record J j 0)
      (record owner j j) (record path j []) j := by
  refine tr.extend atPos 0 j [] (by omega) (by simp) stable ?_
  intro W f d h
  obtain ⟨x,k,pos,i,last,num,v,st,seed,a⟩ := step h
  rw [record_here]
  exact ⟨fun log n t u fail _ _ _ => .store rfl num v seed a
    (under_state (st.trans (newCell_spec x k pos i last)) log n t u fail),fun ne => (ne rfl).elim⟩

variable {birth src : Nat} {p : List Nat}

theorem Trace.write (tr : Trace ready held J owner path l) (atPos : j = l+1)
    (positive : 0 < birth) (orig : Origin J birth p j) (stable : Stable value)
    (step : ∀ {W f d}, ready j W f d →
      ∃ addr s mark put get id x next pos i last,
        Mark W id put get ∧ f.demands birth p id ∧ Numeral id mark ∧ Numeral j pos ∧
        Seed (ready (birth+1)) birth W s ∧ value W f x ∧ value W .any x ∧
        Head d (writer ◃ addr ◃ s ◃ mark ◃ put ◃ x ◃ next ◃ pos ◃ i ◃ last) ∧
        after W f (next ◃ (inc ◃ pos) ◃ i ◃ (replace ◃ last ◃ addr ◃ pos))) :
    Trace (record ready (j+1) after) (record held j value) (record J j 0)
      (record owner j birth) (record path j p) j := by
  refine tr.extend atPos 0 birth p (by omega) (fun _ => ⟨positive,orig⟩) stable ?_
  intro W f d h
  obtain ⟨addr,s,mark,put,get,id,x,next,pos,i,last,mk,dem,nm,np,seed,v,a,st,cont⟩ := step h
  rw [record_prev _ _ (show birth+1 < j+1 from Nat.succ_lt_succ orig.after)]
  have go (log n t u fail) := (under_state st log n t u fail).trans
    (writer_spec addr s mark put x next pos i last log n t u fail)
  constructor
  · intro log n t u fail target nt ne
    have first := (go log n t u fail).trans (choose_spec np nt _ _)
    rw [ite_eq_right ne] at first
    exact .store rfl np v seed cont first
  intro _ log n t u fail token num nt nu
  have endStep := (go log n t u fail).trans (choose_spec np nt _ _)
  rw [ite_eq_left rfl] at endStep
  have hit := endStep.trans (choose_spec nm nu _ _)
  refine ⟨id,put,get,mk,dem,fun eq => ?_,fun ne => ?_⟩
  · rw [ite_eq_left eq] at hit
    exact ⟨_,hit,W,List.prefix_refl _,n,num,.inl ⟨rfl,x,a,rfl⟩⟩
  · rw [ite_eq_right ne] at hit; exact hit

def vacant : At := fun _ _ _ => False

theorem Trace.read (tr : Trace ready held J owner path l) (atPos : j = l+1)
    (positive : 0 < birth) (orig : Origin J birth p j)
    (past : 0 < src) (lt : src < j) (stored : J src = 0) (same : owner src = birth)
    (step : ∀ {W f d}, ready j W f d →
      ∃ b addr init s mark put get id k pos i last,
        Mark W id put get ∧ f.demands birth p id ∧ Numeral id mark ∧ Numeral j pos ∧
        Numeral birth b ∧ Numeral src (last ◃ addr) ∧ Seed (ready (birth+1)) birth W s ∧
        (src = birth → held src W .any init) ∧
        Head d (reader ◃ b ◃ addr ◃ init ◃ s ◃ mark ◃ put ◃ get ◃ k ◃ pos ◃ i ◃ last) ∧
        Resume after (held src) j W k i last ∧
        (∀ V : Marks, W <+: V → ∀ x, held src V .any x →
          after V f (k ◃ x ◃ (inc ◃ pos) ◃ i ◃ last))) :
    Trace (record ready (j+1) after) (record held j vacant) (record J j src)
      (record owner j birth) (record path j p) j := by
  refine tr.extend atPos src birth p (fun _ => ⟨lt,stored,same,Nat.ne_of_gt orig.after⟩)
    (fun _ => ⟨positive,orig⟩) (fun h => h.elim) ?_
  intro W f d h
  obtain ⟨b,addr,init,s,mark,put,get,id,k,pos,i,last,mk,dem,nm,np,nb,ns,seed,a,st,res,keep⟩ := step h
  rw [record_prev _ _ (show birth+1 < j+1 from Nat.succ_lt_succ orig.after)]
  constructor
  · intro log n t u fail target nt ne
    obtain ⟨back,go,applyBack⟩ := reader_spec b addr init s mark put get k pos i last log n t u fail
    have first := go.trans (choose_spec np nt _ _)
    rw [ite_eq_right ne] at first
    exact .read past ns np seed a keep applyBack
      ((under_state st log n t u fail).trans (first.trans (choose_spec ns nb _ _)))
  intro _ log n t u fail token num nt nu
  obtain ⟨_,go,_⟩ := reader_spec b addr init s mark put get k pos i last log n t u fail
  have endStep := go.trans (choose_spec np nt _ _)
  rw [ite_eq_left rfl] at endStep
  have hit := (under_state st log n t u fail).trans (endStep.trans (choose_spec nm nu _ _))
  refine ⟨id,put,get,mk,dem,fun eq => ?_,fun ne => ?_⟩
  · rw [ite_eq_left eq] at hit
    exact ⟨_,hit,W,List.prefix_refl _,n,num,.inr ⟨past,k,i,last,res,rfl⟩⟩
  · rw [ite_eq_right ne] at hit; exact hit

end Languages.SystemF.WithST.NoStrict.Replay
