import Languages.SystemFC.LocalState.Preservation.AtStart
import Languages.SystemFC.LocalState.Regions.Isolation

/-! Paper proof §7.1. Distinguish values accepting type arguments from those accepting term
arguments. The second universal quantifier of `runST` is inside its term argument. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (conDecl conView joinSplit substAll substApp substConstant binInj)
variable {g : WithPrelude source} {n : Nat} {Γ : Env ops n 0 0}
  {e : Tm ops n 0 0} {T : Ty ops n}

abbrev Val (Γ : Env ops n 0 0) (e : Tm ops n 0 0) :=
  Derives finals ⟨val n 0 0 Γ,e⟩

inductive FunctionForm : Tm ops n 0 0 → Prop where
  | lam (A t) : FunctionForm (SystemFC.lam A t)
  | con {a c d} (i) (ts : Fin a → Ty ops n) (gs : Fin c → Co ops n 0)
      (xs : Fin d → Tm ops n 0 0) : FunctionForm (SystemFC.con i ts gs xs)
  | run (A) : FunctionForm (tapp (ST.op .runST) A)
  | op (p s A) : p ≠ Prim.runST → p ≠ .bind → FunctionForm (op2 p s A)
  | bind (s A B) : FunctionForm (tapp (op2 .bind s A) B)
  | partialBind (s A B x) : FunctionForm (app (tapp (op2 .bind s A) B) x)
  | partialRef (s A x p) :
      (p = .writeSTRef ∨ p = .modifySTRef ∨ p = .modifySTRef' ∨ p = Prim.eqSTRef) →
      FunctionForm (app (op2 p s A) x)

inductive PolyForm (Γ : Env ops n 0 0) : Tm ops n 0 0 → Prop where
  | tabs (k t) : Val (Γ.ty k) t → PolyForm Γ (SystemFC.tabs k t)
  | con {a} (i) (ts : Fin a → Ty ops n) : PolyForm Γ ((List.ofFn ts).foldl tapp (dataCon i))
  | op (p) : PolyForm Γ (ST.op p)
  | one (p A) : p ≠ Prim.runST → PolyForm Γ (tapp (ST.op p) A)
  | bind (s A) : PolyForm Γ (op2 .bind s A)

inductive ActionForm : Tm ops n 0 0 → Prop where
  | pure (s A x) : ActionForm (ret s A x)
  | bind (s A B x f) : ActionForm (bindM s A B x f)
  | new (A s x) : ActionForm (newSTRef A s x)
  | get (s A x) : ActionForm (getST s A x)
  | set (s A x y) : ActionForm (setST s A x y)

inductive Canonical (g : WithPrelude source) (Γ : Env ops n 0 0) (e : Tm ops n 0 0) :
    Ty ops n → Prop where
  | poly {k T} : PolyForm Γ e → Canonical g Γ e (all k T)
  | func {A B} : FunctionForm e → Canonical g Γ e (fn A B)
  | evidence (q : Eqn ops n) {B} :
      ((∃ t, e = cabs q.k q.r q.lhs q.rhs t) ∨
      ∃ a c i, ∃ (ts : Fin a → Ty ops n) (gs : Fin c → Co ops n 0),
        e = (List.ofFn gs).foldl capp ((List.ofFn ts).foldl tapp (dataCon i))) →
      Canonical g Γ e (bin implies q.ty B)
  | data {p b c d i} (s : KDecl ops p b c d) (as : Fin p → Ty ops n)
      (ts : Fin b → Ty ops n) (gs : Fin c → Co ops n 0) (xs : Fin d → Tm ops n 0 0) :
      (globals g).constructors i = some ⟨p,b,c,d,s⟩ →
      e = con i (joinVec as ts) gs xs → Base.Arguments (rules g) Γ s (joinVec as ts) gs xs →
      Canonical g Γ e (tyApps (dataTy s.parent) as)
  | action {s A} : ActionForm e → Canonical g Γ e (st s A)
  | ref {ρ i A} : e = loc ρ i A → Canonical g Γ e (stref (region ρ) A)

private theorem primForm {p} (h : Holds g (.has Γ (ST.op p) T)) :
    Canonical g Γ (ST.op p) T := by
  rw [(primType h).1]
  cases p <;> rw [scheme,substAll] <;> exact .poly (.op _)

private theorem oneForm {p A} (h : Holds g (.has Γ (tapp (ST.op p) A) T)) :
    Canonical g Γ (tapp (ST.op p) A) T := by
  cases p
  all_goals
    have eq := (instInv (fun f => primType f) h).1
    rw [eq]
  case runST =>
    simp only [fn,bin,substApp,substConstant]
    exact .func (.run _)
  all_goals rw [substAll]; exact .poly (.one _ _ (by intro e; cases e))

private theorem twoForm {p s A} (ne : p ≠ Prim.runST) (h : Holds g (.has Γ (op2 p s A) T)) :
    Canonical g Γ (op2 p s A) T := by
  cases p
  case runST => exact False.elim (ne rfl)
  all_goals rw [(op2Inv rfl h).1]
  case bind => rw [substAll]; exact .poly (.bind ..)
  all_goals
    simp only [fn,bin,substApp,substConstant]
    exact .func (.op _ _ _ ne (by intro e; cases e))

private theorem partialForm {p s A x}
    (which : p = Prim.writeSTRef ∨ p = .modifySTRef ∨ p = .modifySTRef' ∨ p = .eqSTRef)
    (h : Holds g (.has Γ (app (op2 p s A) x) T)) :
    Canonical g Γ (app (op2 p s A) x) T := by
  obtain ⟨_,f,_⟩ := Base.appInv h
  rcases which with rfl|rfl|rfl|rfl
  all_goals
    have eq := (op2Inv rfl f).1
    simp only [fn,bin,substApp,substConstant] at eq
    rw [(binInj eq).2.2]
    exact .func (.partialRef _ _ _ _ (by simp))

theorem canonical (v : Val Γ e) (h : Holds g (.has Γ e T)) : Canonical g Γ e T := by
  rcases v with ⟨(⟨i,⟨(⟨a,p⟩ | z),eq⟩⟩ | ⟨a,p⟩ | z),ps⟩
  · cases a <;> obtain ⟨rfl⟩ := p <;> cases eq
    case vLam.refl =>
      obtain ⟨_,rfl,_⟩ := Base.lamInv h
      exact .func (.lam ..)
    case vAll.refl =>
      obtain ⟨_,rfl,_⟩ := Base.tabsInv h
      exact .poly (.tabs _ _ (ps (0 : Fin 1)))
    case vCo.refl =>
      rename_i k r a b t
      obtain ⟨_,rfl,_⟩ := Base.cabsInv h
      exact .evidence ⟨k,r,a,b⟩ (.inl ⟨_,rfl⟩)
    case vCon.refl =>
      rename_i a l j i ts gs xs
      obtain ⟨p,b,c,d,s,decl⟩ := conDecl h
      rcases conView decl h with ⟨rfl,rfl,_,_,rfl⟩|⟨rfl,q,_,rfl⟩|⟨_,_,rfl⟩|
        ⟨us,hs,vs,rfl,et,eg,ex,args⟩
      · exact .poly (.con i ts)
      · exact .evidence q (.inr ⟨a,l,i,ts,gs,rfl⟩)
      · exact .func (.con i ts gs xs)
      · refine .data s (fun j => us (j.castAdd b)) (fun j => us (j.natAdd p)) hs vs decl ?_ ?_
        · rw [joinSplit]; unfold con; rw [et,eg,ex]; rfl
        · rw [joinSplit]; exact args
  · cases z
  · cases a <;> obtain ⟨eq⟩ := p <;> cases eq
    case primV.refl => exact primForm h
    case oneTy.refl => exact oneForm h
    case twoTy.refl => exact twoForm (by assumption) h
    case bindTy.refl =>
      rw [(instInv (op2Inv (p := .bind) rfl) h).1]
      simp only [fn,bin,substApp,substConstant]
      exact .func (.bind ..)
    case partialBind.refl =>
      obtain ⟨_,f,_⟩ := Base.appInv h
      have eq := (instInv (op2Inv (p := .bind) rfl) f).1
      simp only [fn,bin,substApp,substConstant] at eq
      rw [(binInj eq).2.2]
      exact .func (.partialBind ..)
    case partialRef.refl => exact partialForm (by assumption) h
    case pureV.refl => rw [(retInv h).1]; exact .action (.pure ..)
    case bindV.refl => rw [(bindInv h).1]; exact .action (.bind ..)
    case newV.refl => rw [(newInv h).1]; exact .action (.new ..)
    case getV.refl => rw [(getInv h).1]; exact .action (.get ..)
    case setV.refl => rw [(setInv h).1]; exact .action (.set ..)
    case locV.refl => rw [(locInv h).1]; exact .ref rfl
  · cases z

end Languages.SystemFC.WithST
