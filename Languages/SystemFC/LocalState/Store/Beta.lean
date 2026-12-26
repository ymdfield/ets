import Languages.SystemFC.LocalState.Store.Substitution
import Languages.SystemFC.LocalState.Typing.Uniqueness
import Languages.SystemFC.Safety.Constructors.Iota

/-! Only type variables are open along evaluation paths. Check locations allocated inside type
abstractions at body depth. In case analysis substitute only the selected branch's argument
sequence. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (appInv lamInv tabsInv tappInv cabsInv cappInv binInj kindVar substId)
variable {g : WithPrelude source} {n p : Nat} {Γ : Env ops n 0 0}
  {A B C : Ty ops n} {e : Tm ops n 0 0} {W : World ops}

theorem betaPreserves {t : Tm ops n 0 1}
    (h : Holds g (.has Γ (app (lam A t) e) B)) (body : plain W n t) (arg : plain W n e) :
    Holds g (.has Γ (subst tvar cvar (snoc var e) t) B) := by
  obtain ⟨_,f,x⟩ := appInv h
  obtain ⟨_,eq,b⟩ := lamInv f
  obtain ⟨_,rfl,rfl⟩ := binInj eq
  have ok := validOfHas x
  rw [← substId B]
  refine termSubst b body ok ?_ (kindVar ok) (fun i => nomatch i) ?_ ?_
  · intro r l ts mem
    exact ⟨_,ts,mem,Nat.le_refl _,fun i => (substId (ts i)).symm⟩
  · intro i; cases i using Fin.lastCases with
    | last => simp only [Env.terms,snoc_last,substId]; exact x
    | cast i => nomatch i
  · intro i; cases i using Fin.lastCases with
    | last => rw [snoc_last]; exact arg
    | cast i => nomatch i

theorem tBetaPreserves {k d} {t : Tm ops (n+1) 0 0}
    (h : Holds g (.has Γ (tapp (tabs k t) A) B)) (body : plain W d t) :
    Holds g (.has Γ (subst (snoc tvar A) cvar var t) B) := by
  obtain ⟨_,_,rfl,f,x⟩ := tappInv h
  obtain ⟨_,eq,b⟩ := tabsInv f
  obtain ⟨rfl,rfl⟩ := Base.allInj eq
  have ok := validOfKind x
  refine termSubst b body ok ?_ ?_ (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
  · intro r l ts mem
    obtain ⟨ys,m,rfl⟩ := storeTy.mp mem
    refine ⟨_,ys,m,Nat.le_refl _,?_⟩
    intro i; simp only [Base.substWeak,snoc_castSucc,substId]; rfl
  · intro i
    cases i using Fin.lastCases with
    | last => simp only [Env.types,snoc_last]; exact x
    | cast i => simp only [Env.types,snoc_castSucc]; exact kindVar ok i

theorem cBetaPreserves {k r γ} {t : Tm ops n 1 0}
    (h : Holds g (.has Γ (capp (cabs k r A B t) γ) C)) (body : plain W n t) :
    Holds g (.has Γ (subst tvar (snoc cvar γ) var t) C) := by
  obtain ⟨_,_,_,_,f,x⟩ := cappInv h
  obtain ⟨_,eq,b⟩ := cabsInv f
  obtain ⟨_,dom,rfl⟩ := binInj eq
  obtain ⟨heads,rfl,rfl⟩ := binInj dom
  cases heads
  have ok := validOfHas f
  rw [← substId C]
  refine termSubst b body ok ?_ (kindVar ok) ?_ (fun i => nomatch i) (fun i => nomatch i)
  · intro r l ts mem
    exact ⟨_,ts,mem,Nat.le_refl _,fun i => (substId (ts i)).symm⟩
  · intro i; cases i using Fin.lastCases with
    | last => simp only [Env.cos,snoc_last,substId]; exact x
    | cast i => nomatch i

theorem iotaPreserves {z} {ks : Alternatives z} {b c d : Fin z → Nat} {i : Fin z}
    {as : Fin p → Ty ops n} {ts : Fin (b i) → Ty ops n} {gs : Fin (c i) → Co ops n 0}
    {xs : Fin (d i) → Tm ops n 0 0} {rhs : ∀ j, Tm ops (n+b j) (0+c j) (0+d j)}
    (h : Holds g (.has Γ (cases ks b c d A (con (ks.val i) (joinVec as ts) gs xs) rhs) B))
    (body : plain W n (rhs i)) (fields : ∀ j, plain W n (xs j)) :
    Holds g (.has Γ (subst (joinVec tvar ts) (joinVec cvar gs) (joinVec var xs) (rhs i)) B) := by
  obtain ⟨rfl,k,_,_,params,ds,_,scrut,branches⟩ := Base.casesInv h
  obtain ⟨_,decl,t⟩ := branches i
  obtain ⟨_,e,vs,eq,args⟩ := Base.conExact decl scrut
  cases eq_of_heq (ofFn_inj (e.trans eq)).2
  have inc : Stores (branchEnv Γ (ds i) params) Γ (joinVec tvar ts) := by
    intro r l ys mem
    change storeSig r l ys ∈ (Base.block Γ (ds i).locals
      (fun j => ((ds i).eqs j).map (substTy (Base.upTy params (b i))))
      (fun j => substTy (Base.upTy params (b i)) ((ds i).fields j))).localDecls at mem
    obtain ⟨ys,m,rfl⟩ := storeBlock.mp mem
    exact ⟨_,ys,m,Nat.le_refl _,fun j => (Base.dropWeak ts (ys j)).symm⟩
  obtain ⟨_,ok,ty,co,tm⟩ := Base.branchMaps (validOfKind k) args @inc
  have plainArgs (j : Fin (0+d i)) : plain W n (joinVec var xs j) := by
    cases j using Fin.addCases with
    | left j => nomatch j
    | right j => rw [joinVec,Fin.addCases_right]; exact fields j
  simpa only [Base.dropWeak] using termSubst t body ok inc ty co tm plainArgs

end Languages.SystemFC.WithST
