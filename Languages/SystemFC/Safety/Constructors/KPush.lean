import Languages.SystemFC.Safety.Constructors.Iota
import Languages.SystemFC.Safety.Constructors.Lift

/-! S_KPush. Use cast projections for the constructor's parent type arguments and reflexivity for
existential arguments. Compose evidence backward on left sides of equalities and forward on
right sides and fields. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} [CoreRules D g] {n u m p b c d : Nat} {Γ : Env E n u m}
  {s : KDecl E p b c d} {i : Symbol .constructor}
  {ts : Fin b → Ty E n} {gs hs : Fin c → Co E n u}
  {xs ys : Fin d → Tm E n u m} {as bs : Fin p → Ty E n}
  {η : Co E n u}

include g

private theorem openAll {ks : Fin p → Kind} {T : Ty E p}
    (h : Derives D (.kind .empty (closeAll ks T) star)) :
    Derives D (.kind (typeContext ks) T star) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    rw [closeAll] at h
    rw [typeContextSucc]
    exact (kindAllInv (ih h)).2

private theorem kindEvidence {qs : Fin c → Eqn E n} {T}
    (h : Derives D (.kind Γ (evidenceTy qs T) star)) :
    (∀ i, Derives D (.kind Γ (qs i).ty star)) ∧ Derives D (.kind Γ T star) := by
  induction c with
  | zero => exact ⟨(fun i => nomatch i),h⟩
  | succ c ih =>
    unfold evidenceTy at h
    rw [List.ofFn_succ,List.foldr_cons] at h
    obtain ⟨a,b⟩ := kindBinInv (k := star) (l := star) (rs := [R,R]) rfl h
    obtain ⟨rest,t⟩ := ih (qs := fun i => qs i.succ) b
    exact ⟨Fin.cases a rest,t⟩

private theorem kindFields {as : Fin d → Ty E n} {T}
    (h : Derives D (.kind Γ (fieldsTy as T) star)) :
    ∀ i, Derives D (.kind Γ (as i) star) := by
  induction d with
  | zero => exact fun i => nomatch i
  | succ d ih =>
    unfold fieldsTy at h
    rw [List.ofFn_succ,List.foldr_cons] at h
    obtain ⟨a,b⟩ := kindBinInv (k := star) (l := star) (rs := [R,R]) rfl h
    exact Fin.cases a (ih (as := fun i => as i.succ) b)

variable [StaticFacts D g] [KindRules D] [SubstRules D]

private theorem pushInputs (wf : WellFormed g (Derives D)) (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (args : Arguments D Γ s (joinVec as ts) gs xs)
    (co : Derives D (.coEq Γ η R (tyApps (dataTy s.parent) as) (tyApps (dataTy s.parent) bs))) :
    let σ := Sum.inr (α := Fin n) ∘ joinVec (fun i : Fin p => nth (i.val+1) η) (fun j => refl (ts j))
    let X := joinVec as ts
    let Y := joinVec bs ts
    (∀ j, Derives D (.kind Γ (Y j) (joinVec s.params s.locals j))) ∧
    (∀ j, let q := s.eqs j
          (q.map (substTy X)).Witness (Derives D) Γ (gs j) ∧
          Lifted g D Γ σ X Y q.lhs q.r ∧ Lifted g D Γ σ X Y q.rhs q.r) ∧
    (∀ j, Lifted g D Γ σ X Y (s.fields j) R) := by
  obtain ⟨kind,_,rs,info,eqs,fields⟩ := wf.2.1 _ _ _ _ _ _ decl
  change Derives D (.kind .empty (closeAll (joinVec s.params s.locals)
    (evidenceTy s.eqs (fieldsTy s.fields (tyApps (dataTy s.parent)
      (fun j : Fin p => tvar (j.castAdd b)))))) star) at kind
  have body := openAll kind
  have types := typeContextTypes (E := E) (joinVec s.params s.locals)
  have inc := supportsTypes (joinVec s.params s.locals) Γ
  obtain ⟨qkind,rest⟩ := kindEvidence body
  have fkind := kindFields rest
  obtain ⟨_,left,right⟩ := StaticFacts.coRegular wf co
  have ok := KindRules.valid left
  have old := args.1
  have fresh (j) : Derives D (.kind Γ (joinVec bs ts j) (joinVec s.params s.locals j)) := by
    have a := old j
    cases j using Fin.addCases with
    | right j => simp only [joinVec,Fin.addCases_right] at a ⊢; exact a
    | left j =>
      simp only [joinVec,Fin.addCases_left] at a ⊢
      obtain ⟨_,l,r⟩ := (kindAppsUnique left right).2 j
      cases KindRules.unique l a; exact r
  refine ⟨fresh,?_⟩
  rw [← types] at old fresh
  have roles : rolesAt g (dataTy s.parent) rs := ⟨_,[],by rw [List.append_nil]; exact info⟩
  have img : LiftImages D Γ (some ∘ joinVec rs (fun _ : Fin b => N))
      (Sum.inr ∘ joinVec (fun i : Fin p => nth (i.val+1) η) (fun j => refl (ts j)))
      (joinVec as ts) (joinVec bs ts) := by
    intro j
    cases j using Fin.addCases with
    | left j =>
      simp only [Function.comp_apply,joinVec,Fin.addCases_left]
      exact ⟨_,rfl,coNth roles (coreProjectable (by intro _ h; cases h) (by intro _ _ h; cases h)) co j⟩
    | right j =>
      have a := args.1 (j.natAdd p)
      simp only [Function.comp_apply,joinVec,Fin.addCases_right] at a ⊢
      exact ⟨_,rfl,coRefl a⟩
  constructor
  · intro j
    have lifted := liftExists inc (eqs j) (qkind j) ok old fresh img (.inr (.inr rfl))
    have a := kindPropInv (qkind j)
    refine ⟨⟨args.2.1 j,KindRules.subst a.1 ok inc old,KindRules.subst a.2 ok inc old⟩,?_⟩
    unfold Eqn.ty propTy at lifted
    rw [binApps] at lifted
    have roles : rolesAt g (equality (s.eqs j).k (s.eqs j).r) (fun _ : Fin 2 => (s.eqs j).r) :=
      ⟨_,[],rfl⟩
    exact ⟨lifted.args roles 0,lifted.args roles 1⟩
  · intro j; exact liftExists inc (fields j) (fkind j) ok old fresh img (.inr (.inr rfl))

theorem pushExists (wf : WellFormed g (Derives D)) (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (args : Arguments D Γ s (joinVec as ts) gs xs)
    (co : Derives D (.coEq Γ η R (tyApps (dataTy s.parent) as) (tyApps (dataTy s.parent) bs))) :
    ∃ hs ys, pushK g (Derives D) Γ s η as bs ts gs hs xs ys := by
  obtain ⟨_,eqs,fields⟩ := pushInputs wf decl args co
  obtain ⟨ls,l⟩ := Classical.axiomOfChoice (fun i => (eqs i).2.1)
  obtain ⟨rs,r⟩ := Classical.axiomOfChoice (fun i => (eqs i).2.2)
  obtain ⟨cs,f⟩ := Classical.axiomOfChoice fields
  exact ⟨fun i => trans (trans (sym (ls i)) (gs i)) (rs i),fun i => castTm (xs i) (cs i),co,
    fun i => ⟨(eqs i).1,_,_,(l i).1,(r i).1,rfl⟩,fun i => ⟨_,(f i).1,rfl⟩⟩

theorem pushArguments (wf : WellFormed g (Derives D)) (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (args : Arguments D Γ s (joinVec as ts) gs xs)
    (push : pushK g (Derives D) Γ s η as bs ts gs hs xs ys) :
    Arguments D Γ s (joinVec bs ts) hs ys := by
  obtain ⟨fresh,eqs,fields⟩ := pushInputs wf decl args push.1
  refine ⟨fresh,?_,?_⟩
  · intro j
    obtain ⟨w,_,_,l,r,e⟩ := push.2.1 j
    rw [e]
    exact coTrans (coTrans (coSym ((eqs j).2.1.typed l)) w.1) ((eqs j).2.2.typed r)
  · intro j
    obtain ⟨_,h,e⟩ := push.2.2 j
    rw [e]; exact castHas (args.2.2 j) ((fields j).typed h)

theorem kPushPreserves {z} {ks : Alternatives z} {l j w : Fin z → Nat}
    {A B} {rhs : ∀ i, Tm E (n+l i) (u+j i) (m+w i)}
    (wf : WellFormed g (Derives D)) (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (push : pushK g (Derives D) Γ s η as bs ts gs hs xs ys)
    (h : Derives D (.has Γ (cases ks l j w A (castTm (con i (joinVec as ts) gs xs) η) rhs) B)) :
    Derives D (.has Γ (cases ks l j w A (con i (joinVec bs ts) hs ys) rhs) B) := by
  obtain ⟨rfl,k,_,_,params,ds,ex,scrut,branches⟩ := casesInv h
  obtain ⟨_,t,co⟩ := castInv scrut
  obtain ⟨_,eq,dst⟩ := StaticFacts.coUnique co push.1
  rw [eq] at t
  obtain ⟨_,_,_,e,args⟩ := conExact decl t
  cases eq_of_heq (ofFn_inj e).2
  have next := conHas (KindRules.valid k) decl (pushArguments wf decl args push)
  rw [resultJoin,← dst] at next
  refine CoreRules.apply ⟨.tmCase _ _ _ _ _ Γ ks l j w ds params _ _ _ _
    ⟨ex,fun j => ⟨(branches j).1,(branches j).2.1⟩⟩,⟨rfl⟩⟩ ?_
  rintro (j | j)
  · exact Fin.cases next (Fin.cases k (fun j => nomatch j)) j
  · exact (branches j).2.2

end Languages.SystemFC.Base
