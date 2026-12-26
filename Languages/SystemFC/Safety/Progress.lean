import Languages.SystemFC.Safety.Canonical
import Languages.SystemFC.Safety.Rewriting.Completeness
import Languages.SystemFC.Safety.Constructors.KPush

/-! Theorem 51. Induct on typing derivations, distinguishing values from cast values. Without
evidence variables, a common reduct of types recovers the value type before casting. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
variable {g : Parameter baseSyntax} {n u m p : Nat}

private def Advances (g : Parameter baseSyntax) (Γ : Env baseSyntax n u m) (e : Tm baseSyntax n u m) :=
  Val g Γ e ∨ (∃ v γ, e = castTm v γ ∧ Val g Γ v) ∨
    ∃ d, (Base g).dyn.Step (.eval n u m Γ) e d

private theorem root {Γ : Env baseSyntax n u m} {e d : Tm baseSyntax n u m}
    (r : Root g (Holds g) (Base g).dyn.Final (.eval n u m Γ) e d) :
    Advances g Γ e := .inr (.inr ⟨d,.root (.inl r)⟩)

private theorem under {Γ : Env baseSyntax n u m} {n' u' m'} {Δ : Env baseSyntax n' u' m'}
    {e d : Tm baseSyntax n' u' m'}
    (f : Frame baseSyntax (.eval n' u' m' Δ) (.eval n u m Γ))
    (h : (Base g).dyn.Step (.eval n' u' m' Δ) e d) :
    Advances g Γ (fill f e) :=
  .inr (.inr ⟨_,Dynamics.Step.under (D := (Base g).dyn) (i := Mode.eval _ _ _ Δ)
    (j := Mode.eval _ _ _ Γ) (.inl f) h⟩)

private theorem valCon {Γ : Env baseSyntax n u m} {a c d} (i)
    (ts : Fin a → Ty baseSyntax n) (gs : Fin c → Co baseSyntax n u) (xs : Fin d → Tm baseSyntax n u m) :
    Val g Γ (con i ts gs xs) :=
  .apply (.inl ⟨.vCon _ _ _ _ _ _ ts gs xs Γ i,⟨rfl⟩⟩) (fun j => nomatch j)

variable {Γ : Env baseSyntax n 0 0} {e x : Tm baseSyntax n 0 0}
  {A B : Ty baseSyntax n} {γ : Co baseSyntax n 0}
  (wf : PreservationReq g) (good : ProgressReq g)
include wf good

private theorem castApps {h : TyConst baseSyntax} {ts : Fin p → Ty baseSyntax n}
    (v : ValueType A) (rigid : ∀ j, h ≠ newTy j)
    (co : Holds g (.coEq Γ γ R A (tyApps h ts))) :
    ∃ us : Fin p → Ty baseSyntax n, A = tyApps h us := by
  obtain ⟨_,l,r⟩ := joinOfCoEq wf good co
  obtain ⟨_,eq,_⟩ := r.spine good rigid
  exact (l.valueHead good v).2.1 _ _ _ eq

private theorem castBin {h C} (v : ValueType A) (rigid : ∀ j, h ≠ newTy j)
    (co : Holds g (.coEq Γ γ R A (bin h B C))) :
    ∃ X Y, A = bin h X Y := by
  rw [binApps] at co
  obtain ⟨us,rfl⟩ := castApps wf good v rigid co
  exact ⟨us 0,us 1,rfl⟩

private theorem appAdvances (h : Holds g (.has Γ e (fn A B))) (x : Tm baseSyntax n 0 0)
    (ih : Advances g Γ e) : Advances g Γ (app e x) := by
  rcases ih with v | ⟨t,η,rfl,v⟩ | ⟨_,step⟩
  · rcases functionForm v h with ⟨t,rfl⟩ | ⟨_,_,_,i,ts,gs,xs,rfl⟩
    · exact root (.sBeta _ _ _ Γ A t x)
    · left
      have val := valCon (g := g) (Γ := Γ) i ts gs (snoc xs x)
      unfold con at val ⊢
      rw [ofFn_snoc,List.foldl_append] at val; exact val
  · obtain ⟨_,ty,co⟩ := castInv h
    obtain ⟨C,D,rfl⟩ := castBin wf good (valueType v ty) (by intro _ e; cases e) co
    exact root (.sPush _ _ _ Γ t η x C D ⟨v,ty⟩)
  · exact under (.sAppCong _ _ _ Γ x) step

private theorem tappAdvances {k T} (h : Holds g (.has Γ e (all k T)))
    (a : Holds g (.kind Γ A k)) (ih : Advances g Γ e) : Advances g Γ (tapp e A) := by
  rcases ih with v | ⟨t,η,rfl,v⟩ | ⟨_,step⟩
  · rcases polyForm v h with ⟨t,rfl,val⟩ | ⟨_,i,ts,rfl⟩
    · exact root (.sTBeta _ _ _ k Γ t A val)
    · left
      have val := valCon (g := g) (Γ := Γ) i (snoc ts A) Fin.elim0 Fin.elim0
      unfold con at val
      rw [ofFn_snoc,List.foldl_append] at val; exact val
  · obtain ⟨_,ty,co⟩ := castInv h
    have j := (joinOfCoEq wf good co).symm
    obtain ⟨U,rfl⟩ := (j.consistent good .poly (valueType v ty)).2 _ _ rfl
    exact root (.sTPush _ _ _ k Γ t η A U ⟨v,ty,a⟩)
  · exact under (.sTAppCong _ _ _ Γ A) step

private theorem cappAdvances {k r C} (h : Holds g (.has Γ e (bin implies (propTy k r A B) C)))
    (a : Holds g (.coEq Γ γ r A B)) (ih : Advances g Γ e) : Advances g Γ (capp e γ) := by
  rcases ih with v | ⟨t,η,rfl,v⟩ | ⟨_,step⟩
  · obtain ⟨q,_,form⟩ := evidenceForm v h
    rcases form with ⟨t,rfl⟩ | ⟨_,_,i,ts,gs,rfl⟩
    · exact root (.sCBeta _ _ _ q.k q.r Γ q.lhs q.rhs t γ)
    · left
      have val := valCon (g := g) (Γ := Γ) i ts (snoc gs γ) Fin.elim0
      unfold con at val
      rw [ofFn_snoc,List.foldl_append] at val; exact val
  · obtain ⟨_,ty,co⟩ := castInv h
    obtain ⟨X,Y,rfl⟩ := castBin wf good (valueType v ty) (by intro _ e; cases e) co
    obtain ⟨⟨l,s,U,V⟩,rfl,_⟩ := evidenceForm v ty
    have dom := (coBin (k := star) (l := star) (r := R) rfl (by intro _ e; cases e) co).1
    obtain ⟨_,_,eq⟩ := castBin wf good (.app (.app .eq)) (by intro _ e; cases e) dom
    cases (binInj eq).1
    have kinds := kindPropInv (kindBinInv (k := star) (l := star) (rs := [R,R]) rfl (termRegular wf h)).1
    exact root (.sCPush _ _ _ l s Γ t η γ U V Y A B ⟨v,ty,a,kinds⟩)
  · exact under (.sCAppCong _ _ _ Γ γ) step

private theorem caseAdvances {z} {ks : Alternatives z} {b c d : Fin z → Nat}
    {ts : Fin p → Ty baseSyntax n} {a} (A : Ty baseSyntax n)
    (rhs : ∀ j, Tm baseSyntax (n+b j) (0+c j) (0+d j))
    (ds : ∀ j, KDecl baseSyntax p (b j) (c j) (d j))
    (side : exhaustive g a ks ∧ ∀ j, (ds j).parent = a ∧
      g.constructors (ks.val j) = some ⟨p,b j,c j,d j,ds j⟩)
    (h : Holds g (.has Γ e (tyApps (dataTy a) ts))) (ih : Advances g Γ e) :
    Advances g Γ (cases ks b c d A e rhs) := by
  rcases ih with v | ⟨t,η,rfl,v⟩ | ⟨_,step⟩
  · obtain ⟨p',b',c',d',i,s,as,us,gs,xs,decl,eq,rfl,_⟩ := dataForm v h
    obtain ⟨heads,rfl,_⟩ := appsInj eq
    cases heads
    obtain ⟨j,rfl⟩ := side.1 _ _ _ _ _ _ decl rfl
    cases decl.symm.trans (side.2 j).2
    exact root (.sIota _ _ _ _ _ ks b c d j as us gs xs rhs Γ A)
  · obtain ⟨_,ty,co⟩ := castInv h
    obtain ⟨_,rfl⟩ := castApps wf good (valueType v ty) (by intro _ e; cases e) co
    obtain ⟨p',b',c',d',i,s,as,us,gs,xs,decl,eq,rfl,args⟩ := dataForm v ty
    obtain ⟨heads,rfl,he⟩ := appsInj eq
    cases heads; cases he
    obtain ⟨hs,ys,push⟩ := pushExists wf decl args co
    exact root (.sKPush _ _ _ _ _ _ _ _ s ks b c d _ ts us gs hs xs ys Γ A i η rhs ⟨decl,push⟩)
  · exact under (.sCaseCong _ ks b c d _ _ _ Γ A rhs) step

private theorem advances (h : Holds g (.has Γ e A)) : Advances g Γ e := by
  let motive : Judgment baseSyntax → Prop
    | @Judgment.has _ _ u m Γ e _ => u = 0 → m = 0 → Advances g Γ e
    | _ => True
  suffices cases : IC.Cases (Base g).staticRules (Base g).staticRules motive from
    cases.derive h rfl rfl
  refine IC.Cases.sum ?_ IC.Cases.empty
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  case' tmCase => rename_i ds ts rhs A e a side
  all_goals intro hu hm; cases hu; cases hm
  case tmVar => rename_i i Γ; exact Fin.elim0 i
  case tmAbs =>
    exact .inl (.apply (.inl ⟨.vLam _ _ _ _ _ _,⟨rfl⟩⟩) (fun j => nomatch j))
  case tmCAbs =>
    exact .inl (.apply (.inl ⟨.vCo _ _ _ _ _ _ _ _ _,⟨rfl⟩⟩) (fun j => nomatch j))
  case tmData =>
    rename_i i decl Γ
    exact .inl (valCon i Fin.elim0 Fin.elim0 Fin.elim0)
  case tmTAbs =>
    rename_i k T Γ t
    rcases ih (0 : Fin 1) rfl rfl with v | ⟨x,γ,eq,v⟩ | ⟨_,step⟩
    · exact .inl (.apply (.inl ⟨.vAll _ _ _ k Γ t,⟨rfl⟩⟩) (Fin.cases v (fun j => nomatch j)))
    · subst t; exact root (.sAPush _ _ _ k Γ x γ v)
    · exact under (.sTAbsCong _ _ _ k Γ) step
  case tmApp => exact appAdvances wf good (ps (0 : Fin 2)) _ (ih (0 : Fin 2) rfl rfl)
  case tmTApp => exact tappAdvances wf good (ps (0 : Fin 2)) (ps (1 : Fin 2)) (ih (0 : Fin 2) rfl rfl)
  case tmCApp => exact cappAdvances wf good (ps (0 : Fin 2)) (ps (1 : Fin 2)) (ih (0 : Fin 2) rfl rfl)
  case tmCast =>
    rename_i B A γ Γ e
    rcases ih (0 : Fin 2) rfl rfl with v | ⟨x,δ,eq,v⟩ | ⟨_,step⟩
    · exact .inr (.inl ⟨_,_,rfl,v⟩)
    · subst e; exact root (.sTrans _ _ _ Γ x δ γ v)
    · exact under (.sCastCong _ _ _ Γ γ) step
  case tmCase =>
    exact caseAdvances wf good A rhs ds side (ps (.inl (0 : Fin 2))) (ih (.inl (0 : Fin 2)) rfl rfl)
  case tmContra =>
    rename_i neq Γ
    exact (neq (nominalHeads wf good (ps (0 : Fin 2)))).elim

theorem progressEval (Γ : Env baseSyntax n 0 0) : ProgressAt (Base g) (.eval n 0 0 Γ) := by
  intro e A h
  rcases advances wf good (Γ := Γ) (e := e) (A := A) h with v | ⟨t,γ,rfl,v⟩ | step
  · exact .inl (.apply (.inl ⟨.done _ _ _ Γ e,⟨rfl⟩⟩) (Fin.cases v (fun i => nomatch i)))
  · exact .inl (.apply (.inl ⟨.castDone _ _ _ Γ t γ,⟨rfl⟩⟩) (Fin.cases v (fun i => nomatch i)))
  · exact .inr step

end Languages.SystemFC.Base
