import Languages.SystemFC.Safety.Constructors.Constructor

/-! Lemmas 49 and 50. Classify typed values by the sort of argument they accept next. Extract
declarations and saturated argument sequences for values of data types. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
variable {g : Parameter baseSyntax} {n u m p : Nat} {Γ : Env baseSyntax n u m}
  {e : Tm baseSyntax n u m} {A B : Ty baseSyntax n}

abbrev Val (g : Parameter baseSyntax) (Γ : Env baseSyntax n u m) (e : Tm baseSyntax n u m) :=
  (Base g).dyn.Final (.val n u m Γ) e

def FunctionForm (A : Ty baseSyntax n) (e : Tm baseSyntax n u m) :=
  (∃ t, e = lam A t) ∨
  ∃ a c d i, ∃ (ts : Fin a → Ty baseSyntax n) (gs : Fin c → Co baseSyntax n u)
    (xs : Fin d → Tm baseSyntax n u m), e = con i ts gs xs

def PolyForm (g : Parameter baseSyntax) (Γ : Env baseSyntax n u m) (k : Kind) (e : Tm baseSyntax n u m) :=
  (∃ t, e = tabs k t ∧ Val g (.ty Γ k) t) ∨
  ∃ a i, ∃ ts : Fin a → Ty baseSyntax n, e = (List.ofFn ts).foldl tapp (dataCon i)

def EvidenceForm (q : Eqn baseSyntax n) (e : Tm baseSyntax n u m) :=
  (∃ t, e = cabs q.k q.r q.lhs q.rhs t) ∨
  ∃ a c i, ∃ (ts : Fin a → Ty baseSyntax n) (gs : Fin c → Co baseSyntax n u),
    e = (List.ofFn gs).foldl capp ((List.ofFn ts).foldl tapp (dataCon i))

def DataForm (g : Parameter baseSyntax) (Γ : Env baseSyntax n u m) (e : Tm baseSyntax n u m)
    (A : Ty baseSyntax n) :=
  ∃ p b c d i, ∃ (s : KDecl baseSyntax p b c d) (as : Fin p → Ty baseSyntax n)
    (ts : Fin b → Ty baseSyntax n) (gs : Fin c → Co baseSyntax n u) (xs : Fin d → Tm baseSyntax n u m),
    g.constructors i = some ⟨p,b,c,d,s⟩ ∧ A = tyApps (dataTy s.parent) as ∧
    e = con i (joinVec as ts) gs xs ∧ Arguments (Base g).staticRules Γ s (joinVec as ts) gs xs

/-- The four cases of Lemma 49. -/
theorem canonical (v : Val g Γ e) (h : Holds g (.has Γ e A)) :
    (∃ B C, A = fn B C ∧ FunctionForm B e) ∨
    (∃ k T, A = all k T ∧ PolyForm g Γ k e) ∨
    (∃ q : Eqn baseSyntax n, ∃ C, A = bin implies q.ty C ∧ EvidenceForm q e) ∨
    DataForm g Γ e A := by
  rcases v with ⟨(⟨rule,sh⟩ | z),ps⟩
  case inr => nomatch z
  cases rule <;> rcases sh with ⟨eq⟩ <;> cases eq
  case inl.vLam =>
    obtain ⟨_,rfl,_⟩ := lamInv h
    exact .inl ⟨_,_,rfl,.inl ⟨_,rfl⟩⟩
  case inl.vAll =>
    obtain ⟨_,rfl,_⟩ := tabsInv h
    exact .inr (.inl ⟨_,_,rfl,.inl ⟨_,rfl,ps (0 : Fin 1)⟩⟩)
  case inl.vCo =>
    rename_i k r a b t
    obtain ⟨_,rfl,_⟩ := cabsInv h
    exact .inr (.inr (.inl ⟨⟨k,r,a,b⟩,_,rfl,.inl ⟨_,rfl⟩⟩))
  case inl.vCon =>
    rename_i a l j i ts gs xs
    obtain ⟨p,b,c,d,s,decl⟩ := conDecl h
    rcases conView decl h with ⟨rfl,rfl,k,T,rfl⟩ | ⟨rfl,q,C,rfl⟩ | ⟨B,C,rfl⟩ |
      ⟨us,hs,vs,rfl,et,eg,ex,args⟩
    · exact .inr (.inl ⟨_,_,rfl,.inr ⟨a,i,ts,rfl⟩⟩)
    · exact .inr (.inr (.inl ⟨q,C,rfl,.inr ⟨a,l,i,ts,gs,rfl⟩⟩))
    · exact .inl ⟨_,_,rfl,.inr ⟨a,l,j,i,ts,gs,xs,rfl⟩⟩
    · refine .inr (.inr (.inr ⟨p,b,c,d,i,s,fun j => us (j.castAdd b),fun j => us (j.natAdd p),
        hs,vs,decl,rfl,?_,?_⟩))
      · rw [joinSplit]; unfold con; rw [et,eg,ex]
      · rw [joinSplit]; exact args

theorem valueData {a} (ts : Fin p → Ty baseSyntax n) : ValueType (tyApps (dataTy a) ts) := by
  induction p with
  | zero => exact .data
  | succ p ih => rw [appsSucc]; exact .app (ih _)

/-- Lemma 50. -/
theorem valueType (v : Val g Γ e) (h : Holds g (.has Γ e A)) : ValueType A := by
  rcases canonical v h with ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩
  · exact .app (.app .fn)
  · exact .poly
  · exact .app (.app .propArrow)
  · exact valueData _

theorem functionForm (v : Val g Γ e) (h : Holds g (.has Γ e (fn A B))) : FunctionForm A e := by
  rcases canonical v h with ⟨_,_,eq,f⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,_,eq,_⟩
  · cases (binInj eq).2.1; exact f
  · cases eq
  · cases (binInj eq).1
  · rw [fn,binApps] at eq; cases (appsInj eq).1

theorem polyForm {k T} (v : Val g Γ e) (h : Holds g (.has Γ e (all k T))) : PolyForm g Γ k e := by
  rcases canonical v h with ⟨_,_,eq,_⟩ | ⟨_,_,eq,f⟩ | ⟨_,_,eq,_⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,_,eq,_⟩
  · cases eq
  · cases (allInj eq).1; exact f
  · cases eq
  · exact (allNeApps eq).elim

theorem evidenceForm (v : Val g Γ e) (h : Holds g (.has Γ e (bin implies A B))) :
    ∃ q : Eqn baseSyntax n, A = q.ty ∧ EvidenceForm q e := by
  rcases canonical v h with ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨q,_,eq,f⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,_,eq,_⟩
  · cases (binInj eq).1
  · cases eq
  · exact ⟨q,(binInj eq).2.1,f⟩
  · rw [binApps] at eq; cases (appsInj eq).1

theorem dataForm {a} {ts : Fin p → Ty baseSyntax n} (v : Val g Γ e)
    (h : Holds g (.has Γ e (tyApps (dataTy a) ts))) : DataForm g Γ e (tyApps (dataTy a) ts) := by
  rcases canonical v h with ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | done
  · rw [fn,binApps] at eq; cases (appsInj eq).1
  · exact (allNeApps eq.symm).elim
  · rw [binApps] at eq; cases (appsInj eq).1
  · exact done

end Languages.SystemFC.Base
