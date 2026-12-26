import Languages.SystemFC.LocalState.Typing.Inversion

/-! Instantiate public operation type schemes. Append each type argument received to the
simultaneous substitution for the scheme. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (appInv tappInv binInj allInj substApp substConstant substAll renameAsSubst)
variable {g : WithPrelude source} {n u m : Nat} {Γ : Env ops n u m}
  {s A B C : Ty ops n} {x y : Tm ops n u m}

/-- Keep derivations of type arguments already inverted in `P`. -/
theorem instInv {p} {σ : Fin p → Ty ops n} {T : Ty ops (p+1)} {P : Prop}
    (ty : ∀ {B}, Holds g (.has Γ x B) → B = substTy σ (all star T) ∧ P)
    (h : Holds g (.has Γ (tapp x A) B)) :
    B = substTy (snoc σ A) T ∧ Holds g (.kind Γ A star) ∧ P := by
  obtain ⟨_,_,rfl,f,a⟩ := tappInv h
  obtain ⟨e,prev⟩ := ty f
  rw [substAll] at e
  obtain ⟨rfl,rfl⟩ := allInj e
  exact ⟨Base.instLast ..,a,prev⟩

theorem primType {p} (h : Holds g (.has Γ (ST.op p) B)) :
    B = substTy (tvar ∘ Fin.elim0) (scheme p) ∧ Holds g (.valid Γ) := by
  obtain ⟨e,v⟩ := primInv h
  exact ⟨e.trans (renameAsSubst ..),v⟩

theorem op2Inv {p} {T : Ty ops 2} (e : scheme p = all star (all star T))
    (h : Holds g (.has Γ (op2 p s A) B)) :
    B = substTy (snoc (snoc (tvar ∘ Fin.elim0) s) A) T ∧
    Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) := by
  have op {C} (k : Holds g (.has Γ (ST.op p) C)) := primType k
  rw [e] at op
  obtain ⟨eq,a,t,_⟩ := instInv (fun f => instInv op f) h
  exact ⟨eq,t,a⟩

theorem substVar {p} (σ : Fin p → Ty ops n) (i : Fin p) : substTy σ (tvar i) = σ i := rfl

scoped macro "instantiateOp " e:ident : tactic => `(tactic|
  simp only [fn,st,stref,bin,unitTy,boolTy,substApp,substConstant,substAll,substVar] at $e:ident)

theorem retInv (h : Holds g (.has Γ (ret s A x) B)) :
    B = st s A ∧ Holds g (.has Γ x A) ∧ Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) := by
  obtain ⟨_,f,a⟩ := appInv h
  obtain ⟨e,k⟩ := op2Inv (p := .pure) rfl f
  instantiateOp e
  obtain ⟨_,rfl,rfl⟩ := binInj e
  exact ⟨rfl,a,k⟩

theorem newInv (h : Holds g (.has Γ (newSTRef A s x) B)) :
    B = st s (stref s A) ∧ Holds g (.has Γ x A) ∧ Holds g (.kind Γ A star) ∧
      Holds g (.kind Γ s star) := by
  obtain ⟨_,f,a⟩ := appInv h
  obtain ⟨e,k⟩ := op2Inv (p := .newSTRef) rfl f
  instantiateOp e
  obtain ⟨_,rfl,rfl⟩ := binInj e
  exact ⟨rfl,a,k⟩

theorem readInv (h : Holds g (.has Γ (readSTRef s A x) B)) :
    B = st s A ∧ Holds g (.has Γ x (stref s A)) := by
  obtain ⟨_,f,a⟩ := appInv h
  have e := (op2Inv (p := .readSTRef) rfl f).1
  instantiateOp e
  obtain ⟨_,rfl,rfl⟩ := binInj e
  exact ⟨rfl,a⟩

theorem writeInv (h : Holds g (.has Γ (writeSTRef s A x y) B)) :
    B = st s unitTy ∧ Holds g (.has Γ x (stref s A)) ∧ Holds g (.has Γ y A) ∧
      Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) := by
  obtain ⟨_,f,b⟩ := appInv h
  obtain ⟨_,k,a⟩ := appInv f
  obtain ⟨e,ty⟩ := op2Inv (p := .writeSTRef) rfl k
  instantiateOp e
  obtain ⟨_,rfl,t⟩ := binInj e
  obtain ⟨_,rfl,rfl⟩ := binInj t
  exact ⟨rfl,a,b,ty⟩

theorem compareInv (h : Holds g (.has Γ (eqSTRef s A x y) B)) :
    B = boolTy ∧ Holds g (.has Γ x (stref s A)) ∧ Holds g (.has Γ y (stref s A)) := by
  obtain ⟨_,f,b⟩ := appInv h
  obtain ⟨_,k,a⟩ := appInv f
  have e := (op2Inv (p := .eqSTRef) rfl k).1
  instantiateOp e
  obtain ⟨_,rfl,t⟩ := binInj e
  obtain ⟨_,rfl,rfl⟩ := binInj t
  exact ⟨rfl,a,b⟩

theorem modifyInv {p} (which : p = Prim.modifySTRef ∨ p = Prim.modifySTRef')
    (h : Holds g (.has Γ (app (app (op2 p s A) x) y) B)) :
    B = st s unitTy ∧ Holds g (.has Γ x (stref s A)) ∧ Holds g (.has Γ y (fn A A)) ∧
      Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) := by
  obtain ⟨_,f,b⟩ := appInv h
  obtain ⟨_,k,a⟩ := appInv f
  have eq : scheme (E := ops) p = scheme .modifySTRef := by rcases which with rfl | rfl <;> rfl
  obtain ⟨e,ty⟩ := op2Inv eq k
  instantiateOp e
  obtain ⟨_,rfl,t⟩ := binInj e
  obtain ⟨_,rfl,rfl⟩ := binInj t
  exact ⟨rfl,a,b,ty⟩

theorem bindInv (h : Holds g (.has Γ (bindM s A B x y) C)) :
    C = st s B ∧ Holds g (.has Γ x (st s A)) ∧ Holds g (.has Γ y (fn A (st s B))) ∧
      Holds g (.kind Γ s star) ∧ Holds g (.kind Γ A star) ∧ Holds g (.kind Γ B star) := by
  obtain ⟨_,f,b⟩ := appInv h
  obtain ⟨_,k,a⟩ := appInv f
  obtain ⟨e,tb,ts,ta⟩ := instInv (op2Inv (p := .bind) rfl) k
  instantiateOp e
  obtain ⟨_,rfl,t⟩ := binInj e
  obtain ⟨_,rfl,rfl⟩ := binInj t
  exact ⟨rfl,a,b,ts,ta,tb⟩

theorem runSTInv (h : Holds g (.has Γ (runST A x) B)) :
    B = A ∧ Holds g (.has Γ x (all star (st (tvar (Fin.last n)) (renameTy Fin.castSucc A)))) ∧
      Holds g (.kind Γ A star) := by
  obtain ⟨_,f,a⟩ := appInv h
  obtain ⟨e,k,_⟩ := instInv (primType (p := .runST)) f
  instantiateOp e
  obtain ⟨_,rfl,rfl⟩ := binInj e
  exact ⟨rfl,a,k⟩

end Languages.SystemFC.WithST
