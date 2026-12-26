import Languages.SystemFC.Safety.Rewriting.Diamond

/-! Appendix F.2, Lemmas 47 and 48. Convert an equality derivation into two sequences rewriting to
a common type at the same role. Exclude only equality variables; term variable counts are
unrestricted. -/
namespace Languages.SystemFC
open ETS ETS.Binding Base Role

section
variable {E : Syntax} [Decl E E]
variable {g : Parameter E} {n m u p : Nat} {r s : Role} {a b : Ty E n}

theorem TypeRedSteps.vector {rs : Fin p → Role} {xs ys : Fin p → Ty E n}
    (f : (Fin p → Ty E n) → Ty E n)
    (congr : ∀ {v w}, (∀ i, TypeRed g (v i) (rs i) (w i)) → TypeRed g (f v) r (f w))
    (h : ∀ i, TypeRedSteps g (xs i) (rs i) (ys i)) :
    TypeRedSteps g (f xs) r (f ys) := by
  induction p with
  | zero => exact .inl (congrArg f (funext fun i => nomatch i))
  | succ p ih =>
    have split (v : Fin (p+1) → Ty E n) :
        snoc (fun i : Fin p => v i.castSucc) (v (Fin.last p)) = v := by
      funext i
      cases i using Fin.lastCases <;> simp only [snoc_last,snoc_castSucc]
    rw [← split xs,← split ys]
    refine TypeRedSteps.trans (b := f (snoc (fun i : Fin p => ys i.castSucc) (xs (Fin.last p))))
      (ih (rs := fun i => rs i.castSucc) (fun v => f (snoc v (xs (Fin.last p)))) ?_
        (fun i => h i.castSucc)) ((h (Fin.last p)).map (fun x => f (snoc (fun i => ys i.castSucc) x)) ?_)
    · intro v w steps
      apply congr
      intro i
      cases i using Fin.lastCases with
      | last => rw [snoc_last,snoc_last]; exact .refl
      | cast j => rw [snoc_castSucc,snoc_castSucc]; exact steps j
    · intro x y step
      apply congr
      intro i
      cases i using Fin.lastCases with
      | last => rw [snoc_last,snoc_last]; exact step
      | cast => rw [snoc_castSucc,snoc_castSucc]; exact .refl

theorem TypeJoin.vector {rs : Fin p → Role} {xs ys : Fin p → Ty E n}
    (f : (Fin p → Ty E n) → Ty E n)
    (congr : ∀ {v w}, (∀ i, TypeRed g (v i) (rs i) (w i)) → TypeRed g (f v) r (f w))
    (h : ∀ i, TypeJoin g (xs i) (rs i) (ys i)) :
    TypeJoin g (f xs) r (f ys) := by
  obtain ⟨zs,steps⟩ := Classical.axiomOfChoice h
  exact ⟨f zs, TypeRedSteps.vector f congr (fun i => (steps i).1),
    TypeRedSteps.vector f congr (fun i => (steps i).2)⟩

theorem TypeJoin.app {x y : Ty E n} (hf : TypeJoin g a r b) (hx : TypeJoin g x N y) :
    TypeJoin g (tyapp a x) r (tyapp b y) := by
  obtain ⟨f,l,r⟩ := hf
  obtain ⟨z,s,t⟩ := hx
  exact ⟨tyapp f z,
    (l.map (fun v => tyapp v x) (fun h => .app h .refl)).trans
      (s.map (tyapp f) (fun h => .app .refl h)),
    (r.map (fun v => tyapp v y) (fun h => .app h .refl)).trans
      (t.map (tyapp f) (fun h => .app .refl h))⟩

theorem TypeJoin.appInvN (good : GoodAxioms g) {x y : Ty E n}
    (j : TypeJoin g (tyapp a x) N (tyapp b y)) : TypeJoin g a N b ∧ TypeJoin g x N y := by
  obtain ⟨_,l,r⟩ := j
  obtain ⟨_,_,rfl,u,v⟩ := l.appInvN good
  obtain ⟨_,_,eq,u',v'⟩ := r.appInvN good
  obtain ⟨rfl,rfl⟩ := appInj eq
  exact ⟨⟨_,u,u'⟩,⟨_,v,v'⟩⟩

theorem TypeJoin.nth (good : GoodAxioms g) {h : TyConst E} {rs : Fin p → Role}
    {xs ys : Fin p → Ty E n} (j : TypeJoin g (tyApps h xs) R (tyApps h ys))
    (roles : rolesAt g h rs) (rigid : ∀ i, h ≠ newTy i) (i : Fin p) :
    TypeJoin g (xs i) (rs i) (ys i) := by
  obtain ⟨_,l,r⟩ := j
  obtain ⟨_,rfl,u⟩ := l.spine good rigid
  obtain ⟨_,eq,v⟩ := r.spine good rigid
  cases (appsEq eq).2
  exact ⟨_,u rs roles i,v rs roles i⟩

theorem TypeJoin.inst (good : GoodAxioms g) {k} {x y : Ty E (n+1)}
    (j : TypeJoin g (all k x) r (all k y)) (t : Ty E n) :
    TypeJoin g (substTy (snoc tvar t) x) r (substTy (snoc tvar t) y) := by
  by_cases hr : r = P
  · subst r; exact ⟨_,.inl rfl,.inr (.single .phantom)⟩
  obtain ⟨_,l,r⟩ := j
  obtain ⟨_,rfl,u⟩ := l.forallInv good hr
  obtain ⟨_,eq,v⟩ := r.forallInv good hr
  cases (allInj eq).2
  exact ⟨_,u.map (substTy (snoc tvar t)) (fun h => h.substitute _),
    v.map (substTy (snoc tvar t)) (fun h => h.substitute _)⟩

theorem projectable.notNew {h : TyConst E} (p : projectable h) : ∀ i, h ≠ newTy i := by
  unfold projectable at p
  generalize Decl.newtypeHeads (A := E) (E := E) = heads at p
  induction heads with
  | nil => exact p
  | cons _ _ ih => exact ih p.2

def Joins (g : Parameter E) : Judgment E → Prop
    | @Judgment.coEq _ _ u _ _ _ r a b => u = 0 → TypeJoin g a r b
    | _ => True

theorem joinCases {D : IC (Judgment E)} (wf : RewriteReady g) (good : GoodAxioms g) :
    IC.Cases D (IC.collect (typing (env := g))) (Joins g) := by
  rintro j ⟨rule,s⟩ ps ih
  clear ps
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals intro hu
  case coSub =>
    obtain ⟨w,l,r⟩ := (show TypeJoin g _ N _ from ih (0 : Fin 1) hu)
    exact ⟨w,l.map id (fun h => h.weaken (.inl rfl)),r.map id (fun h => h.weaken (.inl rfl))⟩
  case coSym => exact TypeJoin.symm (ih (0 : Fin 1) hu)
  case coTrans => exact TypeJoin.trans wf good (ih (0 : Fin 2) hu) (ih (1 : Fin 2) hu)
  case coRefl => exact ⟨_,.inl rfl,.inl rfl⟩
  case coPhantom => exact ⟨_,.inl rfl,.inr (.single .phantom)⟩
  case coAxiom =>
    rename_i decl
    exact ⟨_,.inr (.single (.ax _ decl (.inr (.inr rfl)))),.inl rfl⟩
  case coVar =>
    rename_i i
    subst_vars
    exact Fin.elim0 i
  case coTyCon =>
    rename_i roles
    exact TypeJoin.vector _ (fun h => .tyCon roles h) (fun i => ih (.inr i) hu)
  case coApp => exact TypeJoin.app (ih (0 : Fin 4) hu) (ih (1 : Fin 4) hu)
  case coFamily =>
    exact TypeJoin.vector (rs := fun _ => N) _ (fun h => .tyFam h) (fun i => ih (.inr i) hu)
  case coAll =>
    obtain ⟨w,l,r⟩ := (show TypeJoin g _ _ _ from ih (0 : Fin 3) hu)
    exact ⟨_,l.map (all _) (fun h => .forallTy h),r.map (all _) (fun h => .forallTy h)⟩
  case coNth =>
    rename_i cond
    exact TypeJoin.nth good (ih (0 : Fin 1) hu) cond.1 (projectable.notNew cond.2) _
  case coLeft => exact (TypeJoin.appInvN good (ih (0 : Fin 3) hu)).1
  case coRight => exact (TypeJoin.appInvN good (ih (0 : Fin 3) hu)).2
  case coInst => exact TypeJoin.inst good (ih (0 : Fin 2) hu) _

end

namespace Base
variable {g : Parameter baseSyntax} {n m : Nat} {a b : Ty baseSyntax n} {r : Role}
variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

/-- Lemma 47. `Co_ForAll` adds only a type variable. -/
theorem joinOfCoEq {Γ : Env baseSyntax n 0 m} {γ}
    (h : Holds g (.coEq Γ γ r a b)) : TypeJoin g a r b := by
  have ready := rewriteReady (D := (Base g).staticRules) (g := g) wf (fun a => nomatch a)
    (.sum roleRedCases .empty)
  have cases : IC.Cases (Base g).staticRules (Base g).staticRules (Joins g) :=
    .sum (joinCases ready good) .empty
  exact cases.derive h rfl

/-- Lemma 48. In any local context containing only type variables, representationally equivalent
value types have identical heads. -/
theorem consistent : ContextConsistent g :=
  fun _ _ _ _ _ h => (joinOfCoEq wf good h).consistent good

theorem nominalHeads {h j : TyConst baseSyntax} {γ}
    (co : Holds g (.coEq .empty γ N (constant h) (constant j))) : h = j := by
  obtain ⟨_,l,r⟩ := joinOfCoEq wf good co
  exact constInj ((l.constN good).symm.trans (r.constN good))

end Base
end Languages.SystemFC
