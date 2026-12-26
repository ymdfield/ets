import Languages.SystemF.Backtranslation.Handler

/-! Candidate consumption in §8.3. `save` examines reads in ascending position order. `route` says
that the proof's chosen path passes through this read; it is not passed to the old term. On
that path the goal must be reached without assuming another candidate. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app

def Reaches (P : Expr → Prop) (x : Expr) := ∃ y, Head x y ∧ P y

theorem Reaches.before {P x y} (s : Head x y) (p : Reaches P y) : Reaches P x := by
  obtain ⟨z,t,h⟩ := p
  exact ⟨z,s.trans t,h⟩

theorem choose_spec {i j x y} (hx : Numeral i x) (hy : Numeral j y) (a b : Expr) :
    Head (choose x y a b) (if i = j then a else b) := by
  simpa only [choose,beq_iff_eq] using equalNumber_spec hx hy a b

/-- In both address and history tables, change only entries whose numeric keys match. -/
def Table (f : Nat → Nat) (p : Expr) :=
  ∀ {i x}, Numeral i x → Numeral (f i) (p ◃ x)

theorem table_zero {p} (h : ∀ x, Head (p ◃ x) z) : Table (fun _ => 0) p :=
  fun {_ x} _ => Numeral.before (h x) numeral_zero

theorem table_replace {f p i x j y} (h : Table f p) (a : Numeral i x) (b : Numeral j y) :
    Table (fun k => if i = k then j else f k) (replace ◃ p ◃ x ◃ y) := by
  intro k u c
  refine Numeral.before ((replace_spec p x y u).trans (choose_spec a c _ _)) ?_
  dsimp only
  split
  · exact b
  · exact h c

/-- Each candidate trial may resume with the next candidate on failure. This assumption is
unavailable when the path specifies the current candidate. -/
theorem save_search {J w limit} {history j t : Expr}
    (log : Table J history) (pos : Numeral w j) (target : Numeral limit t)
    (x s next n u fail : Expr) (P : Expr → Prop) (route : Nat → Prop)
    (finish : (∀ r, r < limit → J r = w → ¬route r) →
      Reaches P (next ◃ history ◃ n ◃ t ◃ u ◃ fail))
    (jump : ∀ r, r < limit → J r = w → ∀ R, Numeral r R → ∀ fallback resume,
      (∀ k i last n', Head (resume ◃ k ◃ i ◃ last ◃ n')
        (k ◃ x ◃ (inc ◃ R) ◃ i ◃ last ◃ history ◃ n' ◃ t ◃ u ◃ fallback)) →
      (¬route r → Reaches P fallback) →
      Reaches P (search ◃ s ◃ history ◃ n ◃ R ◃ unused ◃ resume)) :
    Reaches P (save ◃ j ◃ x ◃ s ◃ next ◃ history ◃ n ◃ t ◃ u ◃ fail) := by
  obtain ⟨step,base,init,stop,tryNext⟩ := save_spec j x s next history n t u fail
  let Q := fun (left : Nat) (q : Expr) => ∀ r, r + left = limit → ∀ R, Numeral r R →
    (∀ k, k < r → J k = w → ¬route k) → Reaches P (q ◃ R)
  suffices Q limit (t ◃ step ◃ base) from
    .before init (this 0 (Nat.zero_add _) z numeral_zero (by intro k lt; omega))
  refine target Q step base ?_ ?_ ?_
  · intro l a b st ih r eq R num prev
    exact .before (arg st R) (ih r eq R num prev)
  · intro r eq R _ prev
    exact .before (stop R).steps (finish (by simpa using eq ▸ prev))
  intro l q ih r eq R num prev
  obtain ⟨resume,st,back⟩ := tryNext q R
  refine .before (st.trans (choose_spec (log num) pos _ _)) ?_
  have tail (skip : J r = w → ¬route r) : Reaches P (q ◃ (inc ◃ R)) := by
    apply ih (r+1) (by omega) _ (numeral_succ num)
    intro k lt
    by_cases e : k = r
    · exact e ▸ skip
    · exact prev k (by omega)
  split
  · next e => exact jump r (by omega) e R num _ _ back (fun no => tail (fun _ => no))
  · next e => exact tail (fun h => (e h).elim)

theorem save_main {t} (zero : Numeral 0 t) (j x s next history n u fail : Expr) :
    More (save ◃ j ◃ x ◃ s ◃ next ◃ history ◃ n ◃ t ◃ u ◃ fail)
      (next ◃ history ◃ n ◃ t ◃ u ◃ fail) := by
  obtain ⟨step,base,init,stop,_⟩ := save_spec j x s next history n t u fail
  refine Plus.before init (zero (fun i q => i = 0 →
    More (q ◃ z) (next ◃ history ◃ n ◃ t ◃ u ◃ fail)) step base ?_ ?_ ?_ rfl)
  · exact fun h ih e => Plus.before (arg h z) (ih e)
  · exact fun _ => stop _
  · exact fun _ e => nomatch e

end Languages.SystemF.WithST.NoStrict.Replay
