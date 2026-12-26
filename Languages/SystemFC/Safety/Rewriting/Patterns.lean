import Languages.SystemFC.Safety.Rewriting.Rewrite

/-! Lemmas 41 and 42. Type family left-hand sides contain no type families. Combine substitutions
by free variable occurrence counts. Universally bound variables need not occur linearly. -/
namespace Languages.SystemFC
open ETS ETS.Binding Base Role

variable {E : Syntax} [Decl E E]
variable {g : Parameter E} {n p m : Nat} {a b : Ty E n}
  {t : Ty E p} {count : Fin p → Nat} {σ τ : Fin p → Ty E n}

theorem TypeRed.rename {r} (h : TypeRed g a r b) (ρ : Fin n → Fin m) :
    TypeRed g (renameTy ρ a) r (renameTy ρ b) := by
  rw [renameAsSubst,renameAsSubst]; exact h.substitute _

/-- Nominal rewriting preserves identification by substitution. In the axiom case apply F.1(2e) to
two instances of the same type family axiom. -/
theorem TypeRed.agree (good : GoodAxioms g) (h : TypeRed g a N b)
    {σ τ : Fin n → Ty E m} (e : substTy σ a = substTy τ a) :
    substTy σ b = substTy τ b := by
  generalize hr : N = r at h
  induction h generalizing m with
  | refl => exact e
  | app _ _ f x =>
    rw [substApp,substApp] at e ⊢
    rw [f (appInj e).1 hr,x (appInj e).2 rfl]
  | tyCon | phantom => cases hr
  | forallTy _ ih =>
    rw [substAll,substAll] at e ⊢
    rw [ih (allInj e).2 hr]
  | tyFam _ ih =>
    rw [substFamily,substFamily] at e ⊢
    exact congrArg _ (funext fun i => ih i (congrFun (familyInj e) i) rfl)
  | ax θ decl le =>
    cases hr
    have nom := (show _ = N from by
      rcases le with h | h | h
      · exact h
      · cases h
      · exact h)
    rw [substComp,substComp] at e ⊢
    exact good.2 _ _ _ _ _ _ _ _ decl decl nom nom _ _ _ e

theorem TypeRed.lower (good : GoodAxioms g) {y : Ty E (n+1)}
    (h : TypeRed g (renameTy Fin.castSucc a) N y) :
    ∃ b, TypeRed g a N b ∧ y = renameTy Fin.castSucc b := by
  let drop : Fin (n+1) → Ty E n := snoc tvar (constant arrow)
  have cancel : substTy drop (renameTy Fin.castSucc a) = a := by
    rw [substWeak]; simp only [drop,snoc_castSucc,substId]
  refine ⟨substTy drop y, cancel ▸ h.substitute drop, ?_⟩
  rw [renameAsSubst,substComp,← substId y]
  conv => rhs; rw [substId]
  apply h.agree good
  rw [substId,← substComp,cancel,← renameAsSubst]

theorem TypeRed.varN (good : GoodAxioms g) {i : Fin n} (h : TypeRed g (tvar i) N a) :
    a = tvar i := by
  generalize e : (tvar i : Ty E n) = t at h
  cases h with
  | refl => rfl
  | app | forallTy | tyFam => cases e
  | ax σ decl le =>
    rcases axiomHead good decl σ with ⟨_,_,_,_,_,hr,_⟩ | ⟨_,_,_,_,eq⟩
    · rw [hr] at le; simp [Role.Subrole] at le
    · cases e.trans eq

omit [Decl E E] in
theorem Pattern.agree (pat : Pattern t count) (eq : ∀ i, count i ≠ 0 → σ i = τ i) :
    substTy σ t = substTy τ t := by
  induction pat generalizing n with
  | tv i => exact eq i (by simp)
  | hd => rw [substConstant,substConstant]
  | ap _ _ l r =>
    rw [substApp,substApp]
    congr 1
    · exact l (fun i h => eq i (by dsimp only; omega))
    · exact r (fun i h => eq i (by dsimp only; omega))
  | bind _ ih =>
    rw [substAll,substAll]
    apply congrArg
    apply ih
    intro i h
    cases i using Fin.lastCases with
    | last => simp only [up,snoc_last]
    | cast i => simp only [up,snoc_castSucc,eq i h]

theorem Pattern.pull (good : GoodAxioms g) (pat : Pattern t count)
    (lin : ∀ i, count i ≤ 1 ∨ ∀ y, TypeRed g (σ i) N y → y = σ i)
    (step : TypeRed g (substTy σ t) N b) :
    ∃ τ, (∀ i, TypeRed g (σ i) N (τ i)) ∧ b = substTy τ t := by
  induction pat generalizing n with
  | tv i =>
    refine ⟨fun j => if i = j then b else σ j,?_,?_⟩
    · intro j; dsimp only; split
      · subst j; exact step
      · exact .refl
    · exact (ite_eq_left (rfl : i = i)).symm
  | hd =>
    refine ⟨σ,fun _ => .refl,?_⟩
    rw [substConstant] at step ⊢
    exact TypeRedSteps.constN good (.inr (.single step))
  | @ap p t f u k pt pu l r =>
    rw [substApp] at step
    obtain ⟨x,y,rfl,sx,sy⟩ := step.appInvN good
    dsimp only at lin
    obtain ⟨ρ,rx,rfl⟩ := l (fun i => (lin i).imp_left (by omega)) sx
    obtain ⟨τ,ry,rfl⟩ := r (fun i => (lin i).imp_left (by omega)) sy
    refine ⟨fun i => if f i = 0 then τ i else ρ i,?_,?_⟩
    · intro i; dsimp only; split <;> first | exact rx i | exact ry i
    rw [substApp]
    congr 1
    · exact pt.agree (fun i h => (ite_eq_right h).symm)
    · apply pu.agree
      intro i h
      split
      · rfl
      · have fixed := (lin i).resolve_left (by omega)
        exact (fixed _ (ry i)).trans (fixed _ (rx i)).symm
  | @bind p t f k pat ih =>
    rw [substAll] at step
    obtain ⟨y,rfl,sy⟩ := step.forallInv good (by intro h; cases h)
    have bound : ∀ i, f i ≤ 1 ∨ ∀ y, TypeRed g (up σ i) N y → y = up σ i := by
      intro i
      cases i using Fin.lastCases with
      | last =>
        simp only [up,snoc_last]
        exact .inr fun _ h => h.varN good
      | cast i =>
        simp only [up,snoc_castSucc]
        rcases lin i with l | fixed
        · exact .inl l
        right
        intro z hz
        obtain ⟨w,sw,rfl⟩ := hz.lower good
        rw [fixed _ sw]
    obtain ⟨τ,steps,rfl⟩ := ih bound sy
    have lower (i : Fin p) : ∃ z, TypeRed g (σ i) N z ∧ τ i.castSucc = renameTy Fin.castSucc z := by
      have s := steps i.castSucc
      rw [up,snoc_castSucc] at s
      exact s.lower good
    obtain ⟨ρ,sρ⟩ := Classical.axiomOfChoice lower
    refine ⟨ρ,fun i => (sρ i).1,?_⟩
    have eq : τ = up ρ := by
      funext i
      cases i using Fin.lastCases with
      | last =>
        have s := steps (Fin.last p)
        rw [up,snoc_last] at s ⊢
        exact s.varN good
      | cast i => rw [up,snoc_castSucc]; exact (sρ i).2
    rw [substAll,eq]

private theorem sumZero {f : Fin m → Nat} (e : (List.ofFn f).sum = 0) (i : Fin m) : f i = 0 := by
  induction m with
  | zero => nomatch i
  | succ m ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.add_eq_zero_iff] at e
    exact Fin.cases e.1 (ih e.2) i

private theorem sumOne {f : Fin m → Nat} (e : (List.ofFn f).sum = 1) :
    ∃ i, f i = 1 ∧ ∀ j, f j ≠ 0 → i = j := by
  induction m with
  | zero => simp at e
  | succ m ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.add_eq_one_iff] at e
    rcases e with ⟨z,o⟩ | ⟨o,z⟩
    · obtain ⟨i,v,u⟩ := ih o
      refine ⟨i.succ,v,?_⟩
      intro j h
      cases j using Fin.cases with
      | zero => exact (h z).elim
      | succ j => exact congrArg Fin.succ (u j h)
    · refine ⟨0,o,?_⟩
      intro j h
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (h (sumZero z j)).elim

/-- Each variable's image is determined by the reduct of the argument containing its sole
occurrence. -/
theorem Pattern.pullVec (good : GoodAxioms g) {ts : Fin m → Ty E p}
    {counts : Fin m → Fin p → Nat} {ys : Fin m → Ty E n}
    (pats : ∀ j, Pattern (ts j) (counts j))
    (lin : ∀ i, (List.ofFn fun j => counts j i).sum = 1)
    (steps : ∀ j, TypeRed g (substTy σ (ts j)) N (ys j)) :
    ∃ τ, (∀ i, TypeRed g (σ i) N (τ i)) ∧ ys = fun j => substTy τ (ts j) := by
  obtain ⟨atIndex,unique⟩ := Classical.axiomOfChoice (fun i => sumOne (lin i))
  have each (j : Fin m) (i : Fin p) : counts j i ≤ 1 := by
    by_cases h : counts j i = 0
    · exact h ▸ Nat.zero_le 1
    rw [← (unique i).2 j h]
    exact Nat.le_of_eq (unique i).1
  obtain ⟨ρ,hs⟩ := Classical.axiomOfChoice (fun j =>
    (pats j).pull good (fun i => .inl (each j i)) (steps j))
  refine ⟨fun i => ρ (atIndex i) i,fun i => (hs (atIndex i)).1 i,?_⟩
  funext j
  refine (hs j).2.trans ((pats j).agree ?_)
  intro i h
  simp only [(unique i).2 j h]

end Languages.SystemFC
