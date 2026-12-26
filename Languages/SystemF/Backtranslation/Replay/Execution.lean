import Languages.SystemF.Backtranslation.Replay.Origin
import Languages.SystemF.Backtranslation.Replay.Search

/-! §8.3. Given head reductions up to each operation, use separate inductions for subsearches
before the target and for progress within a search. `ready` represents the term applied
through the operation number, next address and last-store table; `held` represents the stored
term. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased Origin
local infixl:70 " ◃ " => Untyped.app

abbrev Marks := List (Expr × Expr)

/-- `keep` requires matching marks only for occurrences with the specified allocation and history.
Other occurrences may retain marks from earlier searches. -/
inductive Focus where
  | any
  | keep (birth : Nat) (path : List Nat) (token : Nat)

def Focus.through (r : Nat) : Focus → Focus
  | .any => .any
  | .keep b p u => .keep b (r :: p) u

def Focus.demands (i : Nat) (p : List Nat) (u : Nat) : Focus → Prop
  | .any => True
  | .keep b q v => i = b → p = q → u = v

def Mark (W : Marks) (u : Nat) (put get : Expr) :=
  u = 0 ∨ ∃ k, u = k+1 ∧ W[k]? = some (put,get)

theorem Mark.fresh {W : Marks} {put get p g : Expr} {V : Marks}
    (e : W ++ [(put,get)] <+: V) (h : Mark V (W.length+1) p g) : p = put ∧ g = get := by
  obtain ⟨xs,rfl⟩ := e
  rcases h with h | ⟨k,a,b⟩
  · omega
  obtain rfl : W.length = k := Nat.succ.inj a
  simpa [List.append_assoc,List.getElem?_append_right] using b.symm

abbrev At := Marks → Focus → Expr → Prop
abbrev Rep := Nat → At
variable {ready held : Rep} {J owner : Nat → Nat} {path : Nat → List Nat}

/-- The start function returns to just after allocation. The current mark attaches to that
allocation's result. -/
def Seed (restart : At) (i : Nat) (W : Marks) (s : Expr) :=
  ∀ V : Marks, W <+: V → ∀ U, Numeral (V.length+1) U → ∀ put get,
    restart (V ++ [(put,get)]) (.keep i [] (V.length+1)) (s ◃ U ◃ put ◃ get)

/-- Pass the term held at the store position to the continuation returned from the read position.
Append this read to the occurrence's provenance. -/
def Resume (after saved : At) (r : Nat) (W : Marks) (k i last : Expr) :=
  ∀ V : Marks, W <+: V → ∀ f x, saved V f x → ∀ R, Numeral r R →
    after V (f.through r) (k ◃ x ◃ (inc ◃ R) ◃ i ◃ last)

def Answer (after saved value : At) (src t : Nat) (W : Marks)
    (put get : Expr) (q : Expr) :=
  ∃ V : Marks, W <+: V ∧ ∃ n, Numeral V.length n ∧
    ((src = 0 ∧ ∃ x, value V .any x ∧ q = put ◃ x ◃ n) ∨
     (0 < src ∧ ∃ k i last, Resume after saved t V k i last ∧ q = get ◃ k ◃ i ◃ last ◃ n))

abbrev Result (ready held : Rep) (J : Nat → Nat) (t : Nat) :=
  Answer (ready (t+1)) (held (J t)) (held t) (J t) t

/-- The last five arguments. Reuse the original target and mark on return from a subsearch. -/
def runWith (d log n t u fail : Expr) := d ◃ log ◃ n ◃ t ◃ u ◃ fail

/-- Ordinary stores and reads. For reads sourced from allocation, use the initial term. Otherwise
pass a `put` closing over the original continuation to the write side of `search`. -/
inductive Advance (after restart saved value : At) (fromPos birth : Nat)
    (j : Nat) (W : Marks) (f : Focus) (d log n t u fail : Expr) : Prop where
  | store {pos x s next} :
      fromPos = 0 → Numeral j pos → value W f x → Seed restart birth W s →
      after W f next →
      Head (runWith d log n t u fail)
        (runWith (save ◃ pos ◃ x ◃ s ◃ next) log n t u fail) →
      Advance after restart saved value fromPos birth j W f d log n t u fail
  | read {src s put init pos k i last} :
      0 < fromPos → Numeral fromPos src → Numeral j pos → Seed restart birth W s →
      (fromPos = birth → saved W .any init) →
      (∀ V : Marks, W <+: V → ∀ x, saved V .any x →
        after V f (k ◃ x ◃ (inc ◃ pos) ◃ i ◃ last)) →
      (∀ x n', More (put ◃ x ◃ n') (runWith (k ◃ x ◃ (inc ◃ pos) ◃ i ◃ last)
        (replace ◃ log ◃ pos ◃ src) n' t u fail)) →
      Head (runWith d log n t u fail)
        (if fromPos = birth then put ◃ init ◃ n else search ◃ s ◃ log ◃ n ◃ src ◃ put ◃ unused) →
      Advance after restart saved value fromPos birth j W f d log n t u fail

def Hit (after saved value : At) (src birth j : Nat) (p : List Nat)
    (W : Marks) (f : Focus) (d : Expr) :=
  ∀ log n t u fail token, Numeral W.length n → Numeral j t → Numeral token u →
  ∃ id put get, Mark W id put get ∧ f.demands birth p id ∧
    (id = token → Reaches (Answer after saved value src j W put get) (runWith d log n t u fail)) ∧
    (id ≠ token → Head (runWith d log n t u fail) fail)

/-- A finite prefix for one region. `J` is positive only at reads, where it gives the last store
position. `owner` gives the cell's allocation position; `path` gives the provenance of the
operand occurrence. -/
structure Trace (ready held : Rep) (J owner : Nat → Nat) (path : Nat → List Nat)
    (limit : Nat) : Prop where
  source : ∀ r, r ≤ limit → 0 < J r →
    J r < r ∧ J (J r) = 0 ∧ owner (J r) = owner r ∧ r ≠ owner r
  origin : ∀ t, t ≤ limit → t ≠ owner t → 0 < owner t ∧ Origin J (owner t) (path t) t
  weaken : ∀ {j W f x}, held j W f x → ∀ {V}, W <+: V → held j V f x
  advance : ∀ {j W f d}, 0 < j → j ≤ limit → ready j W f d →
    ∀ log n t u fail target, Numeral target t → j ≠ target →
      Advance (ready (j+1)) (ready (owner j+1)) (held (J j)) (held j) (J j) (owner j)
        j W f d log n t u fail
  target : ∀ {j W f d}, j ≤ limit → j ≠ owner j → ready j W f d →
    Hit (ready (j+1)) (held (J j)) (held j) (J j) (owner j) j (path j) W f d

variable {limit : Nat} (tr : Trace ready held J owner path limit)

/-- History beyond the target may remain in the table during search. -/
def Log (J : Nat → Nat) (t : Nat) (log : Expr) :=
  ∃ H, Table H log ∧ ∀ r, r < t → H r = J r

theorem Log.shorten {j t log} (a : Log J t log) (lt : j ≤ t) : Log J j log := by
  obtain ⟨H,h,e⟩ := a
  exact ⟨H,h,fun r l => e r (by omega)⟩

theorem Log.record {j t log R x} (a : Log J t log) (r : Numeral j R) (src : Numeral (J j) x) :
    Log J t (replace ◃ log ◃ R ◃ x) := by
  obtain ⟨H,h,e⟩ := a
  refine ⟨_,table_replace h r src,?_⟩
  intro k l
  split
  · next eq => rw [eq]
  · exact e k l

def SearchAt (ready held : Rep) (J owner : Nat → Nat) (t : Nat) :=
  t ≠ owner t → ∀ {W s log n T}, Seed (ready (owner t+1)) (owner t) W s → Log J t log →
    Numeral W.length n → Numeral t T → ∀ put get,
      Reaches (Result ready held J t W put get) (search ◃ s ◃ log ◃ n ◃ T ◃ put ◃ get)

private theorem read_value {j W s log n src put init}
    (ih : SearchAt ready held J owner (J j))
    (source : J (J j) = 0) (eq : owner (J j) = owner j)
    (seed : Seed (ready (owner j+1)) (owner j) W s) (a : Log J (J j) log)
    (num : Numeral W.length n) (pos : Numeral (J j) src)
    (initial : J j = owner j → held (J j) W .any init) :
    ∃ V : Marks, ∃ x m, W <+: V ∧ held (J j) V .any x ∧ Numeral V.length m ∧
      Head (if J j = owner j then put ◃ init ◃ n else search ◃ s ◃ log ◃ n ◃ src ◃ put ◃ unused)
        (put ◃ x ◃ m) := by
  by_cases b : J j = owner j
  · rw [ite_eq_left b]; exact ⟨W,init,n,List.prefix_refl _,initial b,num,.refl⟩
  rw [ite_eq_right b]
  rw [← eq] at seed b
  obtain ⟨q,h,V,ext,m,nm,ans⟩ := ih b seed a num pos put unused
  rcases ans with ⟨_,x,val,rfl⟩ | ⟨pos,_⟩
  · exact ⟨V,x,m,ext,val,nm,h⟩
  · omega

private def OnPath (J : Nat → Nat) (goal : List Nat) (t j : Nat) (past : List Nat) :=
  ∃ todo, Route J t j todo ∧ goal = todo.reverse ++ past

include tr in
private theorem follow {t : Nat} (bound : t ≤ limit) (access : t ≠ owner t)
    (ih : ∀ r, r < t → SearchAt ready held J owner r)
    (W : Marks) (put get T U : Expr) (target : Numeral t T) (token : Numeral (W.length+1) U)
    (j : Nat) (pos : 0 < j) (le : j ≤ t) (V : Marks) (ext : W ++ [(put,get)] <+: V)
    (past : List Nat) (d log n fail : Expr)
    (rep : ready j V (.keep (owner t) past (W.length+1)) d)
    (table : Log J t log) (num : Numeral V.length n)
    (fallback : ¬OnPath J (path t) t j past → Reaches (Result ready held J t W put get) fail) :
    Reaches (Result ready held J t W put get) (runWith d log n T U fail) := by
  by_cases endPos : j = t
  · subst j
    obtain ⟨id,p,g,ok,demand,yes,no⟩ := tr.target bound access rep log n T U fail _ num target token
    by_cases eq : id = W.length+1
    · subst id
      obtain ⟨rfl,rfl⟩ := Mark.fresh ext ok
      obtain ⟨q,h,B,inc,ans⟩ := yes rfl
      exact ⟨q,h,B,((List.prefix_append _ _).trans ext).trans inc,ans⟩
    · refine .before (no eq) (fallback ?_)
      rintro ⟨todo,route,e⟩
      rw [route.terminal,List.reverse_nil,List.nil_append] at e
      exact eq (demand rfl e)
  · have lt : j < t := by omega
    have remaining : ¬OnPath J (path t) t (j+1) past →
        (∀ r, r < t → J r = j → ¬OnPath J (path t) t (r+1) (r::past)) →
        Reaches (Result ready held J t W put get) fail := by
      intro tail skip
      apply fallback
      rintro ⟨todo,route,e⟩
      rcases route.next lt with h | ⟨r,rs,rfl,src,_,l,h⟩
      · exact tail ⟨_,h,e⟩
      · exact skip r l src ⟨_,h,by simpa [List.reverse_cons] using e⟩
    cases tr.advance pos (by omega) rep log n T U fail _ target (by omega) with
    | @read src s p init R k i last read ns nr seed initial keep back first =>
      obtain ⟨l,a,e,_⟩ := tr.source j (by omega) read
      obtain ⟨B,x,m,inc,val,nm,h⟩ := read_value (put := p) (ih _ (by omega)) a e seed
        (table.shorten (by omega)) num ns initial
      refine .before (first.trans (h.trans (back x m).steps)) ?_
      refine follow bound access ih W put get T U target token (j+1) (by omega) lt B
        (ext.trans inc) past _ _ _ fail (keep B inc x val) (table.record nr ns) nm ?_
      intro tail
      refine remaining tail ?_
      intro r l src
      have := (tr.source r (by omega) (by omega)).2.1
      rw [src] at this; omega
    | @store R x s next _ nr val seed cont first =>
      obtain ⟨H,tab,agree⟩ := table
      refine .before first (save_search tab nr target x s next n U fail _
        (fun r => OnPath J (path t) t (r+1) (r::past)) ?_ ?_)
      · intro skip
        refine follow bound access ih W put get T U target token (j+1) (by omega) lt V
          ext past next log n fail cont ⟨H,tab,agree⟩ num ?_
        intro tail
        exact remaining tail (fun r l e => skip r l ((agree r l).trans e))
      intro r l eq R' nr' rest resume back skip
      have src : J r = j := (agree r l).symm.trans eq
      obtain ⟨more,_,own,acc⟩ := tr.source r (by omega) (by omega)
      rw [src] at own
      rw [own] at seed
      obtain ⟨q,h,B,inc,m,nm,ans⟩ := ih r l acc seed
        (log := log) ⟨H,tab,fun k z => agree k (by omega)⟩ num nr' unused resume
      rcases ans with ⟨a,_⟩ | ⟨_,k,i,last,res,rfl⟩
      · omega
      refine .before (h.trans (back k i last m)) ?_
      have v := tr.weaken val inc
      rw [← src] at v
      exact follow bound access ih W put get T U target token (r+1) (by omega) l B
        (ext.trans inc) (r::past) _ _ _ rest (res B (List.prefix_refl _) _ _ v R' nr')
        ⟨H,tab,agree⟩ nm skip
termination_by t - j
decreasing_by all_goals omega

include tr in
/-- A subsearch target is always smaller than the original target. At search entry, occurrence
provenance supplies a complete path, so candidates cannot run out. -/
theorem Trace.search_at {t} (bound : t ≤ limit) : SearchAt ready held J owner t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro acc W s log n T seed table num target put get
    obtain ⟨_,origin⟩ := tr.origin t bound acc
    have token := numeral_succ num
    have rep := seed W (List.prefix_refl _) _ token put get
    have len : Numeral (W ++ [(put,get)]).length (inc ◃ n) := by simpa using token
    refine .before (search_spec s log n T put get) ?_
    refine follow tr bound acc (fun r l => ih r l (by omega)) W put get T _ target token
      (owner t+1) (by omega) origin.after _ (List.prefix_refl _) [] _ log _ unused rep table len ?_
    exact fun no => False.elim (no ⟨_,origin.route,by simp⟩)

def PrefixLog (J : Nat → Nat) (j : Nat) := Table (fun r => if r < j then J r else 0)

/-- Split a head reduction into at least `k` nonempty segments. -/
inductive Cost : Nat → Expr → Expr → Prop where
  | zero {x y} : Head x y → Cost 0 x y
  | more {k x a y} : Cost k x a → More a y → Cost (k+1) x y

theorem Cost.head {k x y} (s : Cost k x y) : Head x y := by
  induction s with
  | zero h => exact h
  | more _ u ih => exact ih.trans u.steps

theorem Cost.append {k x y z} (s : Cost k x y) (e : Head y z) : Cost k x z := by
  cases s with
  | zero h => exact .zero (h.trans e)
  | more t u => exact .more t (u.after e)

theorem Cost.more_step {k x y} (h : Cost k x y) (p : 0 < k) : More x y := by
  cases h with
  | zero => omega
  | more t u => exact Plus.before t.head u

theorem Cost.far {k x y l} (h : Cost k x y) (v : Long l y) : Long (k+l) x := by
  induction h generalizing l with
  | zero t => rw [Nat.zero_add]; exact v.before t
  | more _ u ih => rw [Nat.add_assoc,Nat.add_comm 1]; exact ih (u.far v)

include tr in
theorem Trace.main_step {j W d log n u} (pos : 0 < j) (le : j ≤ limit)
    (rep : ready j W .any d) (table : PrefixLog J j log) (num : Numeral W.length n) :
    ∃ V : Marks, ∃ d' log' n', W <+: V ∧ ready (j+1) V .any d' ∧ PrefixLog J (j+1) log' ∧
      Numeral V.length n' ∧ More (runWith d log n z u unused) (runWith d' log' n' z u unused) := by
  cases tr.advance pos le rep log n z u unused 0 numeral_zero (by omega) with
  | @read src s p init R k i last read ns nr seed initial keep back first =>
    obtain ⟨lt,a,e,_⟩ := tr.source j le read
    have prefixLog : Log J j log := ⟨_,table,fun r l => ite_eq_left l⟩
    obtain ⟨B,x,m,inc,val,nm,h⟩ := read_value (put := p)
      (tr.search_at (by omega)) a e seed (prefixLog.shorten (by omega)) num ns initial
    refine ⟨B,_,_,m,inc,keep B inc x val,?_,nm,
      Plus.before (first.trans h) (back x m)⟩
    intro r y hy
    have h := table_replace table nr ns hy
    dsimp only at h ⊢
    by_cases e : j = r
    · subst r; simpa using h
    · simpa only [ite_eq_right e,show r < j+1 ↔ r < j by omega] using h
  | @store R x s next a nr val seed cont first =>
    refine ⟨W,next,log,n,List.prefix_refl _,cont,?_,num,
      Plus.before first (save_main numeral_zero R x s next log n u unused)⟩
    intro r y hy
    have h := table hy
    dsimp only at h ⊢
    by_cases e : j = r
    · subst r; simpa [a] using h
    · simpa only [show r < j+1 ↔ r < j by omega] using h

include tr in
theorem Trace.main_cost {d} (init : ∀ nil, Table (fun _ => 0) nil →
    ready 1 [] .any (d ◃ newCell ◃ done ◃ (inc ◃ z) ◃ z ◃ nil)) :
    ∃ V : Marks, ∃ d' log n, ready (limit+1) V .any d' ∧ PrefixLog J (limit+1) log ∧
      Numeral V.length n ∧ Cost (limit+1) (WithFix.erase handler.val ◃ d) (runWith d' log n z z unused) := by
  suffices ∀ j, j ≤ limit → ∃ V : Marks, ∃ d' log n, ready (j+1) V .any d' ∧
      PrefixLog J (j+1) log ∧ Numeral V.length n ∧
      Cost (j+1) (WithFix.erase handler.val ◃ d) (runWith d' log n z z unused) from
    this limit (Nat.le_refl _)
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨nil,h,e⟩ := handler_spec d
    refine ⟨[],_,nil,z,init nil (table_zero e),?_,numeral_zero,.more (.zero .refl) h⟩
    intro i x hx
    have a : J 0 = 0 := by
      by_cases pos : 0 < J 0
      · exact False.elim (Nat.not_lt_zero _ (tr.source 0 (by omega) pos).1)
      · omega
    dsimp only
    split
    · next lt => rw [show i = 0 by omega,a]; exact table_zero e hx
    · exact table_zero e hx
  | succ j ih =>
    intro l
    obtain ⟨V,q,log,n,rep,tab,num,h⟩ := ih (by omega)
    obtain ⟨B,r,k,m,_,t,u,v,s⟩ :=
      tr.main_step (u := z) (by omega) l rep tab num
    exact ⟨B,r,k,m,t,u,v,h.more s⟩

end Languages.SystemF.WithST.NoStrict.Replay
