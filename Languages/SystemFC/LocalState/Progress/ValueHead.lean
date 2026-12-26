import Languages.SystemFC.LocalState.Progress.Canonical

/-! A value's type is universal or an application headed by a constant stable under
representational rewriting. Compare argument counts and universal kinds before and after a
cast at a common reduct. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST ST.Runtime Role
open Base (binApps appsInj binInj allInj)
variable {g : WithPrelude source} {n p : Nat} {Γ : Env ops n 0 0}
  {x : Tm ops n 0 0} {A B T : Ty ops n} {q : Co ops n 0}

theorem Canonical.polyForm {k t} (c : Canonical g Γ x (all k t)) : PolyForm Γ x := by
  generalize eq : all k t = a at c
  cases c <;> try cases eq
  · assumption
  · exact (allNeApps eq).elim

local macro "invertBin " t:term " at " c:ident " with " eq:ident : tactic => `(tactic| (
  generalize $eq : $t = a at $c:ident
  cases $c:ident
  case poly => cases ($eq)
  case data =>
    simp only [fn,st,stref,binApps] at $eq:ident
    cases (appsInj $eq).1
  all_goals try cases (binInj $eq).1))

theorem Canonical.functionForm (c : Canonical g Γ x (fn A B)) : FunctionForm x := by
  invertBin (fn A B) at c with eq
  assumption

theorem Canonical.actionForm (c : Canonical g Γ x (st A B)) : ActionForm x := by
  invertBin (st A B) at c with eq
  assumption

theorem Canonical.location (c : Canonical g Γ x (stref A B)) :
    ∃ ρ i C, x = loc ρ i C := by
  invertBin (stref A B) at c with eq
  exact ⟨_,_,_,by assumption⟩

theorem Canonical.evidenceForm (c : Canonical g Γ x (bin implies A B)) :
    ∃ e : Eqn ops n, A = e.ty ∧ ((∃ t, x = cabs e.k e.r e.lhs e.rhs t) ∨
      ∃ a c i, ∃ (ts : Fin a → Ty ops n) (gs : Fin c → Co ops n 0),
        x = (List.ofFn gs).foldl capp ((List.ofFn ts).foldl tapp (dataCon i))) := by
  invertBin (bin implies A B) at c with eq
  exact ⟨_,(binInj eq).2.1,by assumption⟩

theorem Canonical.dataForm {a} {ts : Fin p → Ty ops n}
    (c : Canonical g Γ x (tyApps (dataTy a) ts)) :
    ∃ b c d i, ∃ (s : KDecl ops p b c d) (us : Fin b → Ty ops n)
      (gs : Fin c → Co ops n 0) (xs : Fin d → Tm ops n 0 0),
      (globals g).constructors i = some ⟨p,b,c,d,s⟩ ∧ a = s.parent ∧
      x = con i (joinVec ts us) gs xs ∧ Base.Arguments (rules g) Γ s (joinVec ts us) gs xs := by
  generalize eq : tyApps (dataTy a) ts = t at c
  cases c
  case poly => exact (allNeApps eq.symm).elim
  case data s as us gs xs decl e h =>
    obtain ⟨head,rfl,he⟩ := appsInj eq
    cases head; cases he
    exact ⟨_,_,_,_,s,us,gs,xs,decl,rfl,e,h⟩
  all_goals
    simp only [fn,st,stref,binApps] at eq
    cases (appsInj eq).1

private theorem rigid (c : Canonical g Γ x T) :
    (∃ k t, T = all k t) ∨
    ∃ p h, ∃ ts : Fin p → Ty ops n, T = tyApps h ts ∧ ∀ i, h ≠ newTy i := by
  cases c
  case poly => exact .inl ⟨_,_,rfl⟩
  case data => exact .inr ⟨_,_,_,rfl,by intro i e; cases e⟩
  all_goals exact .inr ⟨_,_,_,binApps ..,by intro i e; cases e⟩

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

theorem castPoly {k t} (c : Canonical g Γ x T) (co : Holds g (.coEq Γ q R T (all k t))) :
    ∃ u, T = all k u := by
  obtain ⟨_,l,r⟩ := joinOfCoEq wf good co
  obtain ⟨_,rfl,_⟩ := r.forallInv good (by intro e; cases e)
  rcases rigid c with ⟨_,u,rfl⟩|⟨_,_,_,rfl,ne⟩
  · obtain ⟨_,eq,_⟩ := l.forallInv good (by intro e; cases e)
    cases (allInj eq).1
    exact ⟨u,rfl⟩
  · obtain ⟨_,eq,_⟩ := l.spine good ne
    exact (allNeApps eq).elim

theorem castApps {h} {ts : Fin p → Ty ops n} (c : Canonical g Γ x T)
    (ne : ∀ i, h ≠ newTy i) (co : Holds g (.coEq Γ q R T (tyApps h ts))) :
    ∃ us : Fin p → Ty ops n, T = tyApps h us := by
  obtain ⟨_,l,r⟩ := joinOfCoEq wf good co
  obtain ⟨_,rfl,_⟩ := r.spine good ne
  rcases rigid c with ⟨_,_,rfl⟩|⟨_,_,us,rfl,u⟩
  · obtain ⟨_,eq,_⟩ := l.forallInv good (by intro e; cases e)
    exact (allNeApps eq.symm).elim
  · obtain ⟨_,eq,_⟩ := l.spine good u
    obtain ⟨rfl,rfl,_⟩ := appsInj eq
    exact ⟨us,rfl⟩

theorem castBin {h} (c : Canonical g Γ x T) (ne : ∀ i, h ≠ newTy i)
    (co : Holds g (.coEq Γ q R T (bin h A B))) : ∃ U V, T = bin h U V := by
  rw [binApps] at co
  obtain ⟨us,rfl⟩ := castApps wf good c ne co
  exact ⟨us 0,us 1,rfl⟩

theorem equalityHead {k l r s U V}
    (co : Holds g (.coEq Γ q R (propTy k r A B) (propTy l s U V))) : k = l ∧ r = s := by
  obtain ⟨_,a,b⟩ := joinOfCoEq wf good co
  rw [propTy,binApps] at a b
  obtain ⟨_,e,_⟩ := a.spine good (by intro i h; cases h)
  obtain ⟨_,f,_⟩ := b.spine good (by intro i h; cases h)
  cases (appsInj (e.symm.trans f)).1
  exact ⟨rfl,rfl⟩

end Languages.SystemFC.WithST
