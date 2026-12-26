import Languages.SystemFC.LocalState.Progress.Application

/-! Paper proof §7.3. Choose an evaluation position from the last typing rule. In `run`, heap
regions have already been issued, so the next ID is unused even inside. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
variable {g : WithPrelude source} {n p l : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {e : Tm ops n 0 0} {A B : Ty ops n} {q : Co ops n 0}

theorem evalFinal {x : Tm ops n 0 0}
    (v : Val Γ x ∨ ∃ t q, x = castTm t q ∧ Val Γ t) :
    Derives finals ⟨eval n 0 0 Γ,x⟩ := by
  rcases v with v|⟨t,q,rfl,v⟩
  · exact .apply (.inl ⟨_,⟨.inl ⟨.done _ _ _ Γ x,⟨rfl⟩⟩,rfl⟩⟩) (Fin.cases v (fun i => nomatch i))
  · exact .apply (.inl ⟨_,⟨.inl ⟨.castDone _ _ _ Γ t q,⟨rfl⟩⟩,rfl⟩⟩) (Fin.cases v (fun i => nomatch i))

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

private theorem tappProgress {k T} (h : Holds g (.has Γ e (all k T)))
    (a : Holds g (.kind Γ A k)) (ih : Evaluates g w Γ e) : Evaluates g w Γ (tapp e A) := by
  rcases ih with v|⟨t,η,rfl,v⟩|m
  · cases (canonical v h).polyForm with
    | tabs k t val => exact fcMoves (.sTBeta _ _ _ k Γ t A val)
    | con i ts =>
      left
      have u := valCon (Γ := Γ) i (snoc ts A) Fin.elim0 Fin.elim0
      unfold con at u
      rw [ofFn_snoc,List.foldl_append] at u; exact u
    | op p => exact .inl (.apply (.inr (.inl ⟨.oneTy _ _ _ p Γ A,⟨rfl⟩⟩)) (fun i => nomatch i))
    | one p s ne => exact .inl (.apply (.inr (.inl ⟨.twoTy _ _ _ p Γ s A ne,⟨rfl⟩⟩)) (fun i => nomatch i))
    | bind s t => exact .inl (.apply (.inr (.inl ⟨.bindTy _ _ _ Γ s t A,⟨rfl⟩⟩)) (fun i => nomatch i))
  · obtain ⟨_,ty,co⟩ := Base.castInv h
    obtain ⟨U,rfl⟩ := castPoly wf good (canonical v ty) co
    exact fcMoves (.sTPush _ _ _ k Γ t η A U ⟨v,ty,a⟩)
  · exact .inr (.inr (m.under (.inl (.embed (.inl (.sTAppCong _ _ _ Γ A))))))

private theorem cappProgress {k r C} (h : Holds g (.has Γ e (bin implies (propTy k r A B) C)))
    (a : Holds g (.coEq Γ q r A B)) (ih : Evaluates g w Γ e) : Evaluates g w Γ (capp e q) := by
  rcases ih with v|⟨t,η,rfl,v⟩|m
  · obtain ⟨eq,_,form⟩ := (canonical v h).evidenceForm
    rcases form with ⟨t,rfl⟩|⟨_,_,i,ts,gs,rfl⟩
    · exact fcMoves (.sCBeta _ _ _ eq.k eq.r Γ eq.lhs eq.rhs t q)
    · left
      have u := valCon (Γ := Γ) i ts (snoc gs q) Fin.elim0
      unfold con at u
      rw [ofFn_snoc,List.foldl_append] at u; exact u
  · obtain ⟨_,ty,co⟩ := Base.castInv h
    have c := canonical v ty
    obtain ⟨_,Y,rfl⟩ := castBin wf good c (by intro i e; cases e) co
    obtain ⟨⟨l,s,U,V⟩,rfl,_⟩ := c.evidenceForm
    have dom := (Base.coBin (k := star) (l := star) (r := R) rfl
      (Base.coreProjectable (by intro i e; cases e) (by intro i t e; cases e)) co).1
    obtain ⟨rfl,rfl⟩ := equalityHead wf good dom
    have kinds := Base.kindPropInv
      (Base.kindBinInv (k := star) (l := star) (rs := [R,R]) rfl (termRegular wf h)).1
    exact fcMoves (.sCPush _ _ _ _ _ Γ t η q U V Y A B ⟨v,ty,a,kinds⟩)
  · exact .inr (.inr (m.under (.inl (.embed (.inl (.sCAppCong _ _ _ Γ q))))))

private theorem caseProgress {z} {ks : Alternatives z} {b c d : Fin z → Nat}
    {ts : Fin p → Ty ops n} {a} (A : Ty ops n)
    (rhs : ∀ j, Tm ops (n+b j) (0+c j) (0+d j))
    (ds : ∀ j, KDecl ops p (b j) (c j) (d j))
    (side : exhaustive (globals g) a ks ∧ ∀ j, (ds j).parent = a ∧
      (globals g).constructors (ks.val j) = some ⟨p,b j,c j,d j,ds j⟩)
    (h : Holds g (.has Γ e (tyApps (dataTy a) ts))) (ih : Evaluates g w Γ e) :
    Evaluates g w Γ (cases ks b c d A e rhs) := by
  rcases ih with v|⟨t,η,rfl,v⟩|m
  · obtain ⟨_,_,_,_,s,us,gs,xs,decl,rfl,rfl,_⟩ := (canonical v h).dataForm
    obtain ⟨j,rfl⟩ := side.1 _ _ _ _ _ _ decl rfl
    cases decl.symm.trans (side.2 j).2
    exact fcMoves (.sIota _ _ _ _ _ ks b c d j ts us gs xs rhs Γ A)
  · obtain ⟨_,ty,co⟩ := Base.castInv h
    have u := canonical v ty
    obtain ⟨as,rfl⟩ := castApps wf good u (by intro i e; cases e) co
    obtain ⟨_,_,_,i,s,us,gs,xs,decl,rfl,rfl,args⟩ := u.dataForm
    obtain ⟨hs,ys,push⟩ := Base.pushExists (wellFormed.mp wf) decl args co
    exact fcMoves (.sKPush _ _ _ _ _ _ _ _ s ks b c d as ts us gs hs xs ys Γ A i η rhs ⟨decl,push⟩)
  · exact .inr (.inr (m.under (.inl (.embed (.inl (.sCaseCong _ ks b c d _ _ _ Γ A rhs))))))

omit wf good in
private theorem runProgress {r} {z : State ops n 0 0} (ih : Smaller g w l)
    (fresh : unused Γ w.length) (p : present w (closeRun r z)) (lt : weight (closeRun r z) ≤ l)
    (ty : Holds g (.has Γ (closeRun r z) A)) : Evaluates g w Γ (closeRun r z) := by
  obtain ⟨live,u⟩ := (present_run ..).mp p
  have ne : w.length ≠ r := by rintro rfl; simp at live
  obtain ⟨heap,t⟩ := execInv (runInv ty).1
  rw [weightRun] at lt
  have q := Base.coRefl (storeKind (h := z.1) heap.2.1)
  right; right
  rcases ih.2 lt (unusedStore.mpr ⟨ne,fresh⟩) u heap t q
      (fun _ => plain_scope.mpr live) with ⟨x,h⟩|m
  · rcases z with ⟨h',e⟩
    change e = _ at h
    subst e
    exact stMoves (.exit r Γ h' A x)
  · exact m.under (.inr (.inl (.underRun _ _ _ r Γ)))

theorem evalProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w e) (lt : weight e ≤ l) (ty : Holds g (.has Γ e A)) : Evaluates g w Γ e := by
  rcases last ty with ⟨⟨r,s⟩,ps⟩|⟨⟨r,s⟩,ps⟩
  · cases r <;> obtain ⟨eq⟩ := s <;> cases eq
    case tmVar.refl => rename_i i; nomatch i
    case tmAbs.refl =>
      rename_i a _ x
      exact .inl (.apply (.inl ⟨_,⟨.inl ⟨.vLam _ _ _ Γ a x,⟨rfl⟩⟩,rfl⟩⟩) (fun j => nomatch j))
    case tmCAbs.refl =>
      rename_i k r a b _ x
      exact .inl (.apply (.inl ⟨_,⟨.inl ⟨.vCo _ _ _ k r Γ a b x,⟨rfl⟩⟩,rfl⟩⟩) (fun j => nomatch j))
    case tmData.refl =>
      rename_i i decl
      exact .inl (valCon i Fin.elim0 Fin.elim0 Fin.elim0)
    case tmTAbs.refl =>
      rename_i k T t
      rw [weightTabs] at lt
      rcases ih.1 lt (unusedTy.mpr fresh) ((present_tabs ..).mp p)
          (ps (0 : Fin 1)) with v|⟨x,γ,rfl,v⟩|m
      · exact .inl (.apply (.inl ⟨_,⟨.inl ⟨.vAll _ _ _ k Γ t,⟨rfl⟩⟩,rfl⟩⟩)
          (Fin.cases v (fun i => nomatch i)))
      · exact fcMoves (.sAPush _ _ _ k Γ x γ v)
      · exact .inr (.inr (m.under (.inl (.embed (.inl (.sTAbsCong _ _ _ k Γ))))))
    case tmApp.refl => exact appProgress wf good ih fresh p lt ty
    case tmTApp.refl =>
      rw [weightTapp] at lt
      exact tappProgress wf good (ps (0 : Fin 2)) (ps (1 : Fin 2))
        (ih.1 lt fresh ((present_tapp ..).mp p) (ps (0 : Fin 2)))
    case tmCApp.refl =>
      rw [weightCapp] at lt
      exact cappProgress wf good (ps (0 : Fin 2)) (ps (1 : Fin 2))
        (ih.1 lt fresh ((present_capp ..).mp p) (ps (0 : Fin 2)))
    case tmCast.refl =>
      rename_i γ t
      rw [weightCast] at lt
      rcases ih.1 lt fresh ((present_cast ..).mp p).1
          (ps (0 : Fin 2)) with v|⟨x,δ,rfl,v⟩|m
      · exact .inr (.inl ⟨_,_,rfl,v⟩)
      · exact fcMoves (.sTrans _ _ _ Γ x δ γ v)
      · exact .inr (.inr (m.under (.inl (.embed (.inl (.sCastCong _ _ _ Γ γ))))))
    case tmCase.refl =>
      rename_i ds a side ts rhs t
      rw [weightCases] at lt
      exact caseProgress wf good A rhs ds side (ps (.inl (0 : Fin 2)))
        (ih.1 lt fresh ((present_cases ..).mp p) (ps (.inl (0 : Fin 2))))
    case tmContra.refl =>
      rename_i neq
      exact (neq (nominalHeads wf good (ps (0 : Fin 2)))).elim
  · cases r <;> obtain ⟨eq⟩ := s <;> cases eq
    case primTy.refl => exact .inl (.apply (.inr (.inl ⟨.primV _ _ _ _ Γ,⟨rfl⟩⟩)) (fun i => nomatch i))
    case locTy.refl | retiredLocTy.refl =>
      exact .inl (.apply (.inr (.inl ⟨.locV _ _ _ _ _ Γ _,⟨rfl⟩⟩)) (fun i => nomatch i))
    case getTy.refl => exact .inl (.apply (.inr (.inl ⟨.getV _ _ _ Γ _ _ _,⟨rfl⟩⟩)) (fun i => nomatch i))
    case setTy.refl => exact .inl (.apply (.inr (.inl ⟨.setV _ _ _ Γ _ _ _ _,⟨rfl⟩⟩)) (fun i => nomatch i))
    case runTy.refl =>
      rename_i r size ts t xs
      exact runProgress (r := r) (z := (⟨size,ts,xs⟩,t)) ih fresh p lt ty
    case seqTy.refl =>
      rw [weightSeq] at lt
      right; right
      rcases or_assoc.mpr (ih.1 lt fresh (present_seq.mp p) (ps (0 : Fin 2))) with v|m
      · exact stMoves (.force Γ _ _ (evalFinal v))
      · rename_i y
        exact m.under (.inr (.inl (.seqFirst Γ y)))

end Languages.SystemFC.WithST
