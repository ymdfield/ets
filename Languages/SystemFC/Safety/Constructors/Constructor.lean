import Languages.SystemFC.Safety.Substitution.Terms

/-! Constructor declarations and argument sequences. Inspect type arguments from the trailing
universal quantifier and evidence and terms from leading implications and function types.
Distinguish partial from saturated applications by result type. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} [CoreRules D g] {n u m p b c d a l j : Nat} {Γ : Env E n u m}
  {e : Tm E n u m} {A B : Ty E n} {i : Symbol .constructor}
  {s : KDecl E p b c d}

theorem joinSplit {α} (xs : Fin (p+b) → α) :
    joinVec (fun i : Fin p => xs (i.castAdd b)) (fun i : Fin b => xs (i.natAdd p)) = xs := by
  funext i
  cases i using Fin.addCases <;> simp only [joinVec,Fin.addCases_left,Fin.addCases_right]

include g in
private theorem typeFull {ks : Fin a → Kind} {T : Ty E a}
    (f : Derives D (.has Γ e (renameTy Fin.elim0 (closeAll ks T))))
    {ts : Fin a → Ty E n} (args : ∀ i, Derives D (.kind Γ (ts i) (ks i))) :
    Derives D (.has Γ ((List.ofFn ts).foldl tapp e) (substTy ts T)) := by
  induction a with
  | zero =>
    have eq : ts = tvar ∘ Fin.elim0 := funext fun i => nomatch i
    rw [eq]; rw [renameAsSubst] at f; exact f
  | succ a ih =>
    rw [closeAll] at f
    have h := ih f (fun i => args i.castSucc)
    rw [substAll] at h
    have r := tappHas h (args (Fin.last a))
    rw [instLast] at r
    have eq : snoc (fun i : Fin a => ts i.castSucc) (ts (Fin.last a)) = ts := by
      funext i; cases i using Fin.lastCases <;> simp only [snoc_last,snoc_castSucc]
    rw [eq] at r
    rw [List.ofFn_succ_last,List.foldl_append]
    exact r

omit [Decl E E] in
private theorem prefixHas {α} {op : Tm E n u m → α → Tm E n u m}
    (inv : ∀ {e x A}, Derives D (.has Γ (op e x) A) → ∃ B, Derives D (.has Γ e B))
    {xs : List α} (h : Derives D (.has Γ (xs.foldl op e) A)) : ∃ B, Derives D (.has Γ e B) := by
  induction xs generalizing e with
  | nil => exact ⟨_,h⟩
  | cons x xs ih =>
    obtain ⟨_,a⟩ := ih (e := op e x) h
    exact inv a

include g in
private theorem tPrefix {xs : List (Ty E n)} (h : Derives D (.has Γ (xs.foldl tapp e) A)) :
    ∃ B, Derives D (.has Γ e B) := by
  refine prefixHas ?_ h
  intro _ _ _ h
  obtain ⟨_,_,_,f,_⟩ := tappInv h
  exact ⟨_,f⟩

include g in
private theorem cPrefix {xs : List (Co E n u)} (h : Derives D (.has Γ (xs.foldl capp e) A)) :
    ∃ B, Derives D (.has Γ e B) := by
  refine prefixHas ?_ h
  intro _ _ _ h
  obtain ⟨_,_,_,_,f,_⟩ := cappInv h
  exact ⟨_,f⟩

include g in
private theorem xPrefix {xs : List (Tm E n u m)} (h : Derives D (.has Γ (xs.foldl app e) A)) :
    ∃ B, Derives D (.has Γ e B) := by
  refine prefixHas ?_ h
  intro _ _ _ h
  obtain ⟨_,f,_⟩ := appInv h
  exact ⟨_,f⟩

private theorem typeInv [StaticFacts D g] {ks : Fin a → Kind} {T : Ty E a} {xs : List (Ty E n)}
    (f : Derives D (.has Γ e (renameTy Fin.elim0 (closeAll ks T))))
    (h : Derives D (.has Γ (xs.foldl tapp e) A)) :
    (∃ k t, A = all k t) ∨
    ∃ (ts : Fin a → Ty E n) (rest : List (Ty E n)), xs = List.ofFn ts ++ rest ∧
      (∀ i, Derives D (.kind Γ (ts i) (ks i))) := by
  induction a with
  | zero => exact .inr ⟨Fin.elim0,xs,rfl,fun i => nomatch i⟩
  | succ a ih =>
    rw [closeAll] at f
    rcases ih f with done | ⟨ts,rest,rfl,kinds⟩
    · exact .inl done
    have base := typeFull f kinds
    rw [substAll] at base
    rw [List.foldl_append] at h
    cases rest with
    | nil => exact .inl ⟨_,_,StaticFacts.unique h base⟩
    | cons x rest =>
      rw [List.foldl_cons] at h
      obtain ⟨_,first⟩ := tPrefix h
      obtain ⟨_,_,_,fn,arg⟩ := tappInv first
      cases (allInj (StaticFacts.unique fn base)).1
      refine .inr ⟨snoc ts x,rest,by rw [ofFn_snoc,List.append_assoc]; rfl,?_⟩
      intro i
      cases i using Fin.lastCases with
      | last => rw [snoc_last]; exact arg
      | cast i => rw [snoc_castSucc]; exact kinds i

def fieldsTy (as : Fin d → Ty E n) (T : Ty E n) :=
  (List.ofFn as).foldr fn T
def evidenceTy (qs : Fin c → Eqn E n) (T : Ty E n) :=
  (List.ofFn qs).foldr (fun q => bin implies q.ty) T

omit [Decl E E] in
theorem substFields (σ : Fin p → Ty E n) (as : Fin d → Ty E p) (T) :
    substTy σ (fieldsTy as T) = fieldsTy (fun i => substTy σ (as i)) (substTy σ T) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold fieldsTy at *
    rw [List.ofFn_succ,List.ofFn_succ (f := fun i => substTy σ (as i)),List.foldr_cons,List.foldr_cons]
    simp only [fn,bin,substApp,substConstant,ih]

omit [Decl E E] in
theorem substEvidence (σ : Fin p → Ty E n) (qs : Fin c → Eqn E p) (T) :
    substTy σ (evidenceTy qs T) = evidenceTy (fun i => (qs i).map (substTy σ)) (substTy σ T) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    unfold evidenceTy at *
    rw [List.ofFn_succ,List.ofFn_succ (f := fun i => (qs i).map (substTy σ)),List.foldr_cons,List.foldr_cons]
    rw [bin,substApp,substApp,substConstant,ih]
    simp only [bin,Eqn.ty,Eqn.map,substProp]

def resultTy (s : KDecl E p b c d) (ts : Fin (p+b) → Ty E n) :=
  tyApps (dataTy s.parent) (fun i : Fin p => ts (i.castAdd b))

include g in
theorem constructorTypes (ok : Derives D (.valid Γ))
    (decl : g.constructors i = some ⟨p,b,c,d,s⟩) {ts : Fin (p+b) → Ty E n}
    (ty : ∀ j, Derives D (.kind Γ (ts j) (joinVec s.params s.locals j))) :
    Derives D (.has Γ ((List.ofFn ts).foldl tapp (dataCon i))
      (evidenceTy (fun j => (s.eqs j).map (substTy ts))
        (fieldsTy (fun j => substTy ts (s.fields j)) (resultTy s ts)))) := by
  have f : Derives D (.has Γ (dataCon i) (renameTy Fin.elim0 s.ty)) :=
    CoreRules.apply ⟨.tmData _ _ _ _ s _ _ _ Γ i decl,⟨rfl⟩⟩ (Fin.cases ok (fun j => nomatch j))
  change Derives D (.has Γ (dataCon i) (renameTy Fin.elim0 (closeAll (joinVec s.params s.locals)
    (evidenceTy s.eqs (fieldsTy s.fields (tyApps (dataTy s.parent)
      (fun j : Fin p => tvar (j.castAdd b)))))))) at f
  have h := typeFull f ty
  rw [substEvidence,substFields,substApps] at h
  exact h

omit [Decl E E] in
theorem binApps (h : TyConst E) (A B : Ty E n) :
    bin h A B = tyApps h (Fin.cases A (fun _ : Fin 1 => B)) := rfl

private theorem fieldsInv [StaticFacts D g] {as : Fin d → Ty E n} {ts : Fin p → Ty E n}
    {a} {xs : List (Tm E n u m)}
    (f : Derives D (.has Γ e (fieldsTy as (tyApps (dataTy a) ts))))
    (h : Derives D (.has Γ (xs.foldl app e) A)) :
    (∃ B C, A = fn B C) ∨ (A = tyApps (dataTy a) ts ∧
      ∃ vs : Fin d → Tm E n u m, xs = List.ofFn vs ∧ ∀ i, Derives D (.has Γ (vs i) (as i))) := by
  induction d generalizing e xs with
  | zero =>
    cases xs with
    | nil => exact .inr ⟨StaticFacts.unique h f,Fin.elim0,rfl,fun i => nomatch i⟩
    | cons x xs =>
      obtain ⟨_,h'⟩ := xPrefix (xs := xs) (e := app e x) h
      obtain ⟨_,t,_⟩ := appInv h'
      have eq := StaticFacts.unique t f
      unfold fn at eq
      rw [binApps] at eq
      cases (appsInj (ys := ts) eq).1
  | succ d ih =>
    unfold fieldsTy at f
    rw [List.ofFn_succ,List.foldr_cons] at f
    cases xs with
    | nil => exact .inl ⟨_,_,StaticFacts.unique h f⟩
    | cons x xs =>
      rw [List.foldl_cons] at h
      obtain ⟨_,h'⟩ := xPrefix h
      obtain ⟨_,t,arg⟩ := appInv h'
      cases (binInj (StaticFacts.unique t f)).2.1
      rcases ih (as := fun i => as i.succ) (appHas f arg) h with done | ⟨rfl,vs,rfl,typed⟩
      · exact .inl done
      refine .inr ⟨rfl,Fin.cases x vs,?_,?_⟩
      · rw [List.ofFn_succ]; simp only [Fin.cases_zero,Fin.cases_succ]
      · intro i; cases i using Fin.cases with
        | zero => exact arg
        | succ i => exact typed i

private theorem evidenceInv [StaticFacts D g] {qs : Fin c → Eqn E n}
    {gs : List (Co E n u)} {xs : List (Tm E n u m)}
    (f : Derives D (.has Γ e (evidenceTy qs B)))
    (h : Derives D (.has Γ (xs.foldl app (gs.foldl capp e)) A)) :
    (xs = [] ∧ ∃ q : Eqn E n, ∃ C, A = bin implies q.ty C) ∨
    ∃ hs : Fin c → Co E n u, ∃ rest, gs = List.ofFn hs ++ rest ∧
      (∀ i, Derives D (.coEq Γ (hs i) (qs i).r (qs i).lhs (qs i).rhs)) ∧
      Derives D (.has Γ ((List.ofFn hs).foldl capp e) B) := by
  induction c generalizing e gs with
  | zero => exact .inr ⟨Fin.elim0,gs,rfl,(fun i => nomatch i),f⟩
  | succ c ih =>
    unfold evidenceTy at f
    rw [List.ofFn_succ,List.foldr_cons] at f
    cases gs with
    | nil =>
      cases xs with
      | nil => exact .inl ⟨rfl,qs 0,_,StaticFacts.unique h f⟩
      | cons x xs =>
        obtain ⟨_,h'⟩ := xPrefix (xs := xs) (e := app e x) h
        obtain ⟨_,t,_⟩ := appInv h'
        cases (binInj (StaticFacts.unique t f)).1
    | cons x gs =>
      rw [List.foldl_cons] at h
      obtain ⟨_,h'⟩ := xPrefix h
      obtain ⟨_,h'⟩ := cPrefix h'
      obtain ⟨_,_,_,_,t,arg⟩ := cappInv h'
      obtain ⟨eq,rfl,rfl⟩ := binInj (binInj (StaticFacts.unique t f)).2.1
      cases eq
      rcases ih (qs := fun i => qs i.succ) (cappHas f arg) h with done | ⟨hs,rest,rfl,typed,tm⟩
      · exact .inl done
      refine .inr ⟨Fin.cases x hs,rest,?_,?_,?_⟩
      · rw [List.ofFn_succ]; simp only [Fin.cases_zero,Fin.cases_succ,List.cons_append]
      · intro i; cases i using Fin.cases with
        | zero => exact arg
        | succ i => exact typed i
      · rw [List.ofFn_succ]; simp only [Fin.cases_zero,Fin.cases_succ,List.foldl_cons]; exact tm

def Arguments (D : IC (Judgment E)) (Γ : Env E n u m) (s : KDecl E p b c d)
    (ts : Fin (p+b) → Ty E n) (gs : Fin c → Co E n u) (xs : Fin d → Tm E n u m) :=
  (∀ j, Derives D (.kind Γ (ts j) (joinVec s.params s.locals j))) ∧
  (∀ j, let q := s.eqs j
        Derives D (.coEq Γ (gs j) q.r (substTy ts q.lhs) (substTy ts q.rhs))) ∧
  (∀ j, Derives D (.has Γ (xs j) (substTy ts (s.fields j))))

theorem conView [StaticFacts D g] [SubstRules D] {ts : Fin a → Ty E n} {gs : Fin l → Co E n u}
    {xs : Fin j → Tm E n u m}
    (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (h : Derives D (.has Γ (con i ts gs xs) A)) :
    (l = 0 ∧ j = 0 ∧ ∃ k t, A = all k t) ∨
    (j = 0 ∧ ∃ q : Eqn E n, ∃ C, A = bin implies q.ty C) ∨
    (∃ B C, A = fn B C) ∨
    ∃ ts' gs' xs', A = resultTy s ts' ∧ List.ofFn ts = List.ofFn ts' ∧
      List.ofFn gs = List.ofFn gs' ∧ List.ofFn xs = List.ofFn xs' ∧
      Arguments D Γ s ts' gs' xs' := by
  have ok := SubstRules.valid h
  have f : Derives D (.has Γ (dataCon i) (renameTy Fin.elim0 s.ty)) :=
    CoreRules.apply ⟨.tmData _ _ _ _ s _ _ _ Γ i decl,⟨rfl⟩⟩ (Fin.cases ok (fun j => nomatch j))
  unfold con at h
  obtain ⟨_,x⟩ := xPrefix h
  obtain ⟨_,cappH⟩ := cPrefix x
  unfold KDecl.ty at f
  rcases typeInv f cappH with ⟨k,t,rfl⟩ | ⟨us,rest,eq,kinds⟩
  · cases l with
    | succ l =>
      rw [List.ofFn_succ,List.foldl_cons] at x
      obtain ⟨_,first⟩ := cPrefix x
      obtain ⟨_,_,_,_,a,_⟩ := cappInv first
      cases StaticFacts.unique a cappH
    | zero =>
      cases j with
      | zero => exact .inl ⟨rfl,rfl,_,_,StaticFacts.unique h cappH⟩
      | succ j =>
        rw [List.ofFn_succ,List.foldl_cons] at h
        obtain ⟨_,first⟩ := xPrefix h
        obtain ⟨_,a,_⟩ := appInv first
        cases StaticFacts.unique a cappH
  have base := constructorTypes ok decl kinds
  rw [eq,List.foldl_append] at cappH h
  cases rest with
  | cons y rest =>
    rw [List.foldl_cons] at cappH
    obtain ⟨_,first⟩ := tPrefix cappH
    obtain ⟨_,_,_,t,_⟩ := tappInv first
    have bad := StaticFacts.unique t base
    cases c with
    | succ c => unfold evidenceTy at bad; rw [List.ofFn_succ,List.foldr_cons] at bad; cases bad
    | zero =>
      unfold evidenceTy at bad; rw [List.ofFn_zero,List.foldr_nil] at bad
      cases d with
      | succ d => unfold fieldsTy at bad; rw [List.ofFn_succ,List.foldr_cons] at bad; cases bad
      | zero => exact (allNeApps (h := dataTy s.parent) (ys := fun i : Fin p => us (i.castAdd b)) bad).elim
  | nil =>
    rw [List.append_nil] at eq
    rw [List.foldl_nil] at h
    rcases evidenceInv base h with ⟨empty,done⟩ | ⟨hs,rest,eq',co,typed⟩
    · have len := congrArg List.length empty
      simp only [List.length_ofFn,List.length_nil] at len
      exact .inr (.inl ⟨len,done⟩)
    rw [eq',List.foldl_append] at h
    cases rest with
    | cons y rest =>
      rw [List.foldl_cons] at h
      obtain ⟨_,first⟩ := xPrefix h
      obtain ⟨_,first⟩ := cPrefix first
      obtain ⟨_,_,_,_,t,_⟩ := cappInv first
      have bad := StaticFacts.unique t typed
      cases d with
      | succ d => unfold fieldsTy at bad; rw [List.ofFn_succ,List.foldr_cons] at bad; cases (binInj bad).1
      | zero =>
        rw [binApps] at bad
        cases (appsInj (j := dataTy s.parent) (ys := fun i : Fin p => us (i.castAdd b)) bad).1
    | nil =>
      rw [List.append_nil] at eq'
      rw [List.foldl_nil] at h
      rcases fieldsInv (ts := fun i : Fin p => us (i.castAdd b)) (a := s.parent) typed h with
        done | ⟨rfl,vs,eq'',tm⟩
      · exact .inr (.inr (.inl done))
      exact .inr (.inr (.inr ⟨us,hs,vs,rfl,eq,eq',eq'',kinds,co,tm⟩))

include g in
theorem conDecl {ts : Fin a → Ty E n} {gs : Fin l → Co E n u}
    {xs : Fin j → Tm E n u m} (h : Derives D (.has Γ (con i ts gs xs) A)) :
    ∃ p b c d, ∃ s : KDecl E p b c d, g.constructors i = some ⟨p,b,c,d,s⟩ := by
  unfold con at h
  obtain ⟨_,h⟩ := xPrefix h
  obtain ⟨_,h⟩ := cPrefix h
  obtain ⟨_,h⟩ := tPrefix h
  obtain ⟨_,_,_,_,_,decl,_⟩ := dataInv h
  exact ⟨_,_,_,_,_,decl⟩

theorem conData [StaticFacts D g] [SubstRules D] {ts : Fin a → Ty E n} {gs : Fin l → Co E n u}
    {xs : Fin j → Tm E n u m} {k t} {args : Fin k → Ty E n}
    (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    (h : Derives D (.has Γ (con i ts gs xs) (tyApps (dataTy t) args))) :
    ∃ ts' gs' xs', tyApps (dataTy t) args = resultTy s ts' ∧ List.ofFn ts = List.ofFn ts' ∧
      List.ofFn gs = List.ofFn gs' ∧ List.ofFn xs = List.ofFn xs' ∧ Arguments D Γ s ts' gs' xs' := by
  rcases conView decl h with ⟨_,_,_,_,eq⟩ | ⟨_,_,_,eq⟩ | ⟨_,_,eq⟩ | done
  · exact (allNeApps eq.symm).elim
  · rw [binApps] at eq; cases (appsInj eq).1
  · rw [fn,binApps] at eq; cases (appsInj eq).1
  · exact done

include g in
private theorem fieldsHas {as : Fin d → Ty E n} {xs : Fin d → Tm E n u m}
    (f : Derives D (.has Γ e (fieldsTy as A))) (args : ∀ j, Derives D (.has Γ (xs j) (as j))) :
    Derives D (.has Γ ((List.ofFn xs).foldl app e) A) := by
  induction d generalizing e with
  | zero => exact f
  | succ d ih =>
    unfold fieldsTy at f
    rw [List.ofFn_succ,List.foldr_cons] at f
    rw [List.ofFn_succ,List.foldl_cons]
    exact ih (appHas f (args 0)) (fun i => args i.succ)

include g in
private theorem evidenceHas {qs : Fin c → Eqn E n} {gs : Fin c → Co E n u}
    (f : Derives D (.has Γ e (evidenceTy qs A)))
    (args : ∀ j, Derives D (.coEq Γ (gs j) (qs j).r (qs j).lhs (qs j).rhs)) :
    Derives D (.has Γ ((List.ofFn gs).foldl capp e) A) := by
  induction c generalizing e with
  | zero => exact f
  | succ c ih =>
    unfold evidenceTy at f
    rw [List.ofFn_succ,List.foldr_cons] at f
    rw [List.ofFn_succ,List.foldl_cons]
    exact ih (cappHas f (args 0)) (fun i => args i.succ)

include g in
theorem conHas (ok : Derives D (.valid Γ)) (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    {ts gs xs} (args : Arguments D Γ s ts gs xs) :
    Derives D (.has Γ (con i ts gs xs) (resultTy s ts)) :=
  fieldsHas (evidenceHas (constructorTypes ok decl args.1) args.2.1) args.2.2

end Languages.SystemFC.Base
