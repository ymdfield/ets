import Languages.SystemFC.Consistency
import Languages.SystemFC.Safety.Typing.Types

/-! Appendix F.2. Substitution, role changes and reflexive transitive closure for type rewriting. -/
namespace Languages.SystemFC
open ETS Base Role Relation

section
variable {E : Syntax} [Decl E E]
variable {g : Parameter E} {n p m : Nat} {r s : Role} {a b c : Ty E n}

/-- Lemma 37. Compose two substitutions when applying an axiom. -/
theorem TypeRed.substitute (h : TypeRed g a r b) (σ : Fin n → Ty E m) :
    TypeRed g (substTy σ a) r (substTy σ b) := by
  induction h generalizing m with
  | refl => exact .refl
  | app _ _ f x => rw [substApp,substApp]; exact .app (f σ) (x σ)
  | tyCon roles _ ih => rw [substApps,substApps]; exact .tyCon roles (fun i => ih i σ)
  | forallTy _ ih => rw [substAll,substAll]; exact .forallTy (ih (up σ))
  | tyFam _ ih => rw [substFamily,substFamily]; exact .tyFam (fun i => ih i σ)
  | ax τ decl le => rw [substComp,substComp]; exact .ax _ decl le
  | phantom => exact .phantom

theorem Role.Subrole.trans {t : Role} (rs : r.Subrole s) (st : s.Subrole t) : r.Subrole t := by
  rcases rs with h | h | rfl
  · exact .inl h
  · subst s; rcases st with h | h | rfl
    · cases h
    · exact .inr (.inl h)
    · exact .inr (.inl rfl)
  · exact st

/-- Lemma 39. Rewriting along a type constant's role sequence admits weakening only from R to P. -/
theorem TypeRed.weaken (h : TypeRed g a r b) (le : r.Subrole s) : TypeRed g a s b := by
  induction h with
  | refl => exact .refl
  | app _ x f _ => exact .app (f le) x
  | tyCon roles args _ =>
    rcases le with h | rfl | rfl
    · cases h
    · exact .phantom
    · exact .tyCon roles args
  | forallTy _ ih => exact .forallTy (ih le)
  | tyFam args _ => exact .tyFam args
  | ax σ decl hr => exact .ax σ decl (hr.trans le)
  | phantom =>
    rcases le with h | rfl | rfl
    · cases h
    · exact .phantom
    · exact .phantom

theorem TypeRedSteps.chain (h : TypeRedSteps g a r b) :
    TransGen (fun x y => TypeRed g x r y) a b := by
  rcases h with rfl | h
  · exact .single .refl
  · exact h

theorem TypeRedSteps.trans (ab : TypeRedSteps g a r b) (bc : TypeRedSteps g b r c) :
    TypeRedSteps g a r c := .inr (ab.chain.trans bc.chain)

theorem TypeRedSteps.map (h : TypeRedSteps g a r b) (f : Ty E n → Ty E m)
    (step : ∀ {x y}, TypeRed g x r y → TypeRed g (f x) s (f y)) :
    TypeRedSteps g (f a) s (f b) := by
  right
  replace h := h.chain
  induction h with
  | single h => exact .single (step h)
  | tail _ h ih => exact .tail ih (step h)

theorem TypeJoin.symm (h : TypeJoin g a r b) : TypeJoin g b r a := by
  obtain ⟨w,l,r⟩ := h
  exact ⟨w,r,l⟩

theorem rolesUnique {h : TyConst E} {rs ss : Fin p → Role}
    (r : rolesAt g h rs) (s : rolesAt g h ss) : rs = ss := by
  obtain ⟨_,_,hr⟩ := r
  obtain ⟨_,_,hs⟩ := s
  have e := List.append_inj_left (Prod.mk.inj (Option.some.inj (hr.symm.trans hs))).2
    (by simp only [List.length_ofFn])
  funext i
  have l : i.val < (List.ofFn rs).length := by simp
  have l' : i.val < (List.ofFn ss).length := by simp
  exact (List.getElem_ofFn l).symm.trans ((List.getElem_of_eq e l).trans (List.getElem_ofFn l'))

theorem rolesInit {h : TyConst E} {rs : Fin (p+1) → Role} (r : rolesAt g h rs) :
    rolesAt g h (fun i : Fin p => rs i.castSucc) := by
  obtain ⟨k,t,hr⟩ := r
  rw [List.ofFn_add (n := p) (m := 1),List.append_assoc] at hr
  exact ⟨k,_,hr⟩

section
omit [Decl E E]
theorem familyNeApps {f : Symbol (.family m)} {xs : Fin m → Ty E n}
    {h : TyConst E} {ys : Fin p → Ty E n} : family f xs ≠ tyApps h ys := by
  intro e
  cases p with
  | zero => cases e
  | succ => rw [appsSucc] at e; cases e

theorem allNeApps {k} {t : Ty E (n+1)}
    {h : TyConst E} {ys : Fin p → Ty E n} : all k t ≠ tyApps h ys := by
  intro e
  cases p with
  | zero => cases e
  | succ => rw [appsSucc] at e; cases e

theorem axiomHead (good : GoodAxioms g) {i : Symbol (.axiomName p)} {ks} {q : Eqn E p}
    (decl : g.axioms i = some (ks,q)) (σ : Fin p → Ty E n) :
    (∃ j k rs, g.nt j = some (k,rs) ∧ rs.length = p ∧ q.r = R ∧
      substTy σ q.lhs = tyApps (newTy j) σ) ∨
    (∃ m, ∃ (f : Symbol (.family m)) (ts : Fin m → Ty E n),
      q.r = N ∧ substTy σ q.lhs = family f ts) := by
  rcases good.1 _ _ _ _ decl with ⟨j,k,rs,nt,⟨lhs,r⟩,len,_⟩ | ⟨m,f,ts,_,lhs,r,_⟩
  · left
    refine ⟨j,k,rs,nt,len,r,?_⟩
    rw [lhs,substApps]; rfl
  · right
    exact ⟨m,f,_,r,by rw [lhs,substFamily]⟩

end

theorem TypeRed.forallInv (good : GoodAxioms g) {k} {x : Ty E (n+1)}
    (h : TypeRed g (all k x) r b) (nr : r ≠ P) :
    ∃ y, b = all k y ∧ TypeRed g x r y := by
  generalize e : all k x = t at h
  cases h with
  | refl => exact ⟨x,e.symm,.refl⟩
  | app => cases e
  | tyCon => exact (allNeApps e).elim
  | forallTy h => obtain ⟨rfl,rfl⟩ := allInj e; exact ⟨_,rfl,h⟩
  | tyFam => cases e
  | ax σ decl =>
    rcases axiomHead good decl σ with ⟨_,_,_,_,_,_,h⟩ | ⟨_,_,_,_,h⟩
    · exact (allNeApps (e.trans h)).elim
    · cases e.trans h
  | phantom => exact (nr rfl).elim

theorem TypeRed.appInvN (good : GoodAxioms g) {x : Ty E n}
    (h : TypeRed g (tyapp a x) N b) :
    ∃ f y, b = tyapp f y ∧ TypeRed g a N f ∧ TypeRed g x N y := by
  generalize e : tyapp a x = t at h
  cases h with
  | refl => exact ⟨a,x,e.symm,.refl,.refl⟩
  | app f y => obtain ⟨rfl,rfl⟩ := appInj e; exact ⟨_,_,rfl,f,y⟩
  | forallTy | tyFam => cases e
  | ax σ decl le =>
    rcases axiomHead good decl σ with ⟨_,_,_,_,_,hr,_⟩ | ⟨_,_,_,_,h⟩
    · rw [hr] at le; simp [Role.Subrole] at le
    · cases e.trans h

/-- Lemma 40. Even for a newtype, a prefix lacking some axiom arguments can be decomposed. -/
theorem TypeRed.spine (good : GoodAxioms g) {h : TyConst E}
    {xs : Fin p → Ty E n} (red : TypeRed g (tyApps h xs) R b)
    (rigid : ∀ j k rs, h = newTy j → g.nt j = some (k,rs) → p < rs.length) :
    ∃ ys : Fin p → Ty E n, b = tyApps h ys ∧
      ∀ rs, rolesAt g h rs → ∀ i, TypeRed g (xs i) (rs i) (ys i) := by
  induction p generalizing b with
  | _ =>
    generalize e : tyApps h xs = t at red
    cases red with
    | refl => exact ⟨xs,e.symm,fun _ _ _ => .refl⟩
    | tyCon roles args =>
      obtain ⟨rfl,rfl,he⟩ := appsInj e
      cases he
      refine ⟨_,rfl,fun rs ok => ?_⟩
      rw [rolesUnique ok roles]
      exact args
    | forallTy => exact (allNeApps e.symm).elim
    | tyFam => exact (familyNeApps e.symm).elim
    | ax σ decl =>
      rcases axiomHead good decl σ with ⟨j,k,rs,nt,len,_,eq⟩ | ⟨_,_,_,_,eq⟩
      · obtain ⟨hj,arity,_⟩ := appsInj (e.trans eq)
        exact (Nat.ne_of_lt (rigid j k rs hj nt) (arity.trans len.symm)).elim
      · exact (familyNeApps (e.trans eq).symm).elim
    | app f x =>
      first | cases e | (
      rename_i p ih _ _ _ z
      rw [appsSucc] at e
      obtain ⟨rfl,rfl⟩ := appInj e
      obtain ⟨ys,rfl,steps⟩ := ih f (fun j k rs eq nt => Nat.lt_of_succ_lt (rigid j k rs eq nt))
      refine ⟨Binding.snoc ys z,?_,?_⟩
      · rw [appsSucc,Binding.snoc_last]
        simp only [Binding.snoc_castSucc]
      · intro rs ok i
        cases i using Fin.lastCases with
        | last => rw [Binding.snoc_last]; exact x.weaken (.inl rfl)
        | cast i => rw [Binding.snoc_castSucc]; exact steps _ (rolesInit ok) i)

theorem TypeRedSteps.spine (good : GoodAxioms g) {h : TyConst E}
    {xs : Fin p → Ty E n} (red : TypeRedSteps g (tyApps h xs) R b)
    (rigid : ∀ j, h ≠ newTy j) :
    ∃ ys : Fin p → Ty E n, b = tyApps h ys ∧
      ∀ rs, rolesAt g h rs → ∀ i, TypeRedSteps g (xs i) (rs i) (ys i) := by
  replace red := red.chain
  induction red with
  | single r =>
    obtain ⟨ys,eq,steps⟩ := r.spine good (fun j _ _ e _ => (rigid j e).elim)
    exact ⟨ys,eq,fun rs ok i => .inr (.single (steps rs ok i))⟩
  | tail _ r ih =>
    obtain ⟨ys,rfl,steps⟩ := ih
    obtain ⟨zs,eq,steps'⟩ := r.spine good (fun j _ _ e _ => (rigid j e).elim)
    exact ⟨zs,eq,fun rs ok i => .inr (.tail (steps rs ok i).chain (steps' rs ok i))⟩

theorem TypeRedSteps.appInvN (good : GoodAxioms g) {x : Ty E n}
    (red : TypeRedSteps g (tyapp a x) N b) :
    ∃ f y, b = tyapp f y ∧ TypeRedSteps g a N f ∧ TypeRedSteps g x N y := by
  replace red := red.chain
  induction red with
  | single h =>
    obtain ⟨_,_,rfl,l,r⟩ := h.appInvN good
    exact ⟨_,_,rfl,.inr (.single l),.inr (.single r)⟩
  | tail _ h ih =>
    obtain ⟨_,_,rfl,l,r⟩ := ih
    obtain ⟨_,_,rfl,l',r'⟩ := h.appInvN good
    exact ⟨_,_,rfl,.inr (.tail l.chain l'),.inr (.tail r.chain r')⟩

theorem TypeRedSteps.forallInv (good : GoodAxioms g) {k} {x : Ty E (n+1)}
    (red : TypeRedSteps g (all k x) r b) (nr : r ≠ P) :
    ∃ y, b = all k y ∧ TypeRedSteps g x r y := by
  replace red := red.chain
  induction red with
  | single h =>
    obtain ⟨_,rfl,step⟩ := h.forallInv good nr
    exact ⟨_,rfl,.inr (.single step)⟩
  | tail _ h ih =>
    obtain ⟨_,rfl,l⟩ := ih
    obtain ⟨_,rfl,l'⟩ := h.forallInv good nr
    exact ⟨_,rfl,.inr (.tail l.chain l')⟩

theorem TypeRedSteps.constN (good : GoodAxioms g) {h : TyConst E}
    (red : TypeRedSteps g (constant h) N b) : b = constant h := by
  have step : ∀ {y : Ty E n}, TypeRed g (constant h) N y → y = constant h := by
    intro y r
    generalize e : (constant h : Ty E n) = t at r
    cases r with
    | refl => rfl
    | app | tyFam | forallTy => cases e
    | ax σ decl le =>
      rcases axiomHead good decl σ with ⟨_,_,_,_,_,hr,_⟩ | ⟨_,_,_,_,eq⟩
      · rw [hr] at le; simp [Role.Subrole] at le
      · cases e.trans eq
  replace red := red.chain
  induction red with
  | single r => exact step r
  | tail _ r ih => exact step (ih ▸ r)

end

variable {g : Parameter baseSyntax} {n p m : Nat} {a b : Ty baseSyntax n} {r : Role}

theorem ValueType.notNew {h : TyConst baseSyntax} {xs : Fin p → Ty baseSyntax n}
    (v : ValueType (tyApps h xs)) : ∀ j, h ≠ newTy j := by
  rintro j rfl
  induction p with
  | zero =>
    change ValueType (constant (newTy j)) at v
    generalize e : (constant (newTy j) : Ty baseSyntax n) = t at v
    cases v <;> first | cases e | cases constInj e
  | succ p ih =>
    rw [appsSucc] at v
    generalize e : tyapp _ _ = t at v
    cases v <;> try cases e
    case app h => exact ih ((appInj e).1 ▸ h)

theorem ValueType.left {x : Ty baseSyntax n} (v : ValueType (tyapp a x)) : ValueType a := by
  generalize e : tyapp a x = t at v
  cases v <;> try cases e
  case app h => exact (appInj e).1 ▸ h

theorem ValueType.args {h : TyConst baseSyntax} {xs : Fin p → Ty baseSyntax n}
    (v : ValueType (tyApps h xs)) (ys : Fin p → Ty baseSyntax n) : ValueType (tyApps h ys) := by
  induction p with
  | zero => exact v
  | succ p ih =>
    rw [appsSucc] at v ⊢
    exact .app (ih v.left _)

/-- Lemma 45. Rewriting a value type preserves value types. The head can also be identified
backward. -/
theorem TypeRed.valueHead (good : GoodAxioms g) (red : TypeRed g a R b) (v : ValueType a) :
    ValueType b ∧
    (∀ h p (ys : Fin p → Ty baseSyntax n), b = tyApps h ys →
      ∃ xs : Fin p → Ty baseSyntax n, a = tyApps h xs) ∧
    (∀ k y, b = all k y → ∃ x, a = all k x) := by
  induction v generalizing b with
  | data | fn | propArrow | eq =>
    obtain ⟨ys,rfl,_⟩ := TypeRed.spine (p := 0) (xs := Fin.elim0) good red
      (by intro j k rs e; cases e)
    exact ⟨by constructor,fun _ _ ys eq => ⟨ys,eq⟩,fun _ y eq => ⟨y,eq⟩⟩
  | poly =>
    obtain ⟨y,rfl,_⟩ := red.forallInv good (by intro e; cases e)
    exact ⟨.poly,fun _ _ _ e => (allNeApps e).elim,fun _ _ e => by
      obtain ⟨rfl,_⟩ := allInj e; exact ⟨_,rfl⟩⟩
  | @app t u v ih =>
    generalize eq : tyapp t u = a at red
    cases red with
    | refl => exact ⟨eq ▸ v.app,fun _ _ ys e => ⟨ys,e⟩,fun _ y e => ⟨y,e⟩⟩
    | app l _ =>
      obtain ⟨rfl,rfl⟩ := appInj eq
      obtain ⟨w,back,_⟩ := ih l
      refine ⟨w.app,?_,fun _ _ e => by cases e⟩
      rintro h (_ | p) ys e
      · cases e
      · rw [appsSucc] at e
        obtain ⟨xs,rfl⟩ := back _ _ _ (appInj e).1
        refine ⟨Binding.snoc xs u,?_⟩
        rw [appsSucc,Binding.snoc_last]; simp only [Binding.snoc_castSucc]
    | tyCon roles args =>
      rename_i p' h' rs xs ys
      have w := v.app (s := u)
      rw [eq] at w
      refine ⟨w.args ys,?_,fun _ _ e => (allNeApps e.symm).elim⟩
      intro h p zs e
      obtain ⟨rfl,rfl,_⟩ := appsInj e
      exact ⟨_,rfl⟩
    | forallTy | tyFam => cases eq
    | ax σ decl =>
      rcases axiomHead good decl σ with ⟨j,_,_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩
      · have w := v.app (s := u)
        rw [eq,e] at w
        exact (w.notNew j rfl).elim
      · cases eq.trans e

theorem TypeRedSteps.valueHead (good : GoodAxioms g) (red : TypeRedSteps g a R b)
    (v : ValueType a) :
    ValueType b ∧
    (∀ h p (ys : Fin p → Ty baseSyntax n), b = tyApps h ys →
      ∃ xs : Fin p → Ty baseSyntax n, a = tyApps h xs) ∧
    (∀ k y, b = all k y → ∃ x, a = all k x) := by
  replace red := red.chain
  induction red with
  | single h => exact h.valueHead good v
  | tail _ h ih =>
    obtain ⟨w,l,r⟩ := h.valueHead good ih.1
    exact ⟨w,fun j p ys e => (l j p ys e).elim (ih.2.1 j p),
      fun k y e => (r k y e).elim (ih.2.2 k)⟩

/-- Lemma 46. Compare value type heads via a common reduct. -/
theorem TypeJoin.consistent (good : GoodAxioms g) (j : TypeJoin g a R b) :
    TypeConsistent a b := by
  obtain ⟨t,l,r⟩ := j
  intro va vb
  obtain ⟨_,heads,polys⟩ := r.valueHead good vb
  constructor
  · rintro h p xs rfl
    obtain ⟨ys,e,_⟩ := l.spine good va.notNew
    exact ⟨p,heads h p ys e⟩
  · rintro k x rfl
    obtain ⟨y,e,_⟩ := l.forallInv good (by intro h; cases h)
    exact polys k y e

end Languages.SystemFC
