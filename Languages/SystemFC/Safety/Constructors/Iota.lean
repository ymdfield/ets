import Languages.SystemFC.Safety.Constructors.Constructor

/-! S_Iota. The result type determines parent arguments. Replace only the existential type,
equality and term variables newly bound in the branch with actual constructor arguments. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding
section
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} [CoreRules D g] {n u m p b c d l a : Nat} {Γ : Env E n u m}
  {s : KDecl E p b c d} {i : Symbol .constructor}
  {ts : Fin b → Ty E n} {gs : Fin c → Co E n u} {xs : Fin d → Tm E n u m}
  {as : Fin p → Ty E n} {A : Ty E n}

omit [Decl E E] in
theorem resultJoin (s : KDecl E p b c d) (as : Fin p → Ty E n)
    (ts : Fin b → Ty E n) : resultTy s (joinVec as ts) = tyApps (dataTy s.parent) as := by
  simp only [resultTy,joinVec,Fin.addCases_left]

theorem conExact [StaticFacts D g] [SubstRules D] (decl : g.constructors i = some ⟨p,b,c,d,s⟩)
    {us : Fin l → Ty E n} {args : Fin a → Ty E n} {t}
    (h : Derives D (.has Γ (con i (joinVec us ts) gs xs) (tyApps (dataTy t) args))) :
    t = s.parent ∧ List.ofFn args = List.ofFn us ∧
      ∃ vs, List.ofFn us = List.ofFn vs ∧ Arguments D Γ s (joinVec vs ts) gs xs := by
  obtain ⟨ys,hs,zs,eq,ey,eh,ez,hargs⟩ := conData decl h
  obtain ⟨total,he⟩ := ofFn_inj ey
  have len : l = p := by omega
  subst l
  cases he
  cases eq_of_heq (ofFn_inj eh).2
  cases eq_of_heq (ofFn_inj ez).2
  rw [resultJoin] at eq
  obtain ⟨heads,rfl,he⟩ := appsInj eq
  cases heads; cases he
  exact ⟨rfl,rfl,_,rfl,hargs⟩

omit [Decl E E] in
theorem dropWeak (ts : Fin b → Ty E n) (A : Ty E n) :
    substTy (joinVec tvar ts) (renameTy (Fin.castAdd b) A) = A := by
  rw [renameAsSubst,substComp]
  have eq : (fun i : Fin n => substTy (joinVec tvar ts) (tvar (i.castAdd b))) = tvar := by
    funext i; change joinVec tvar ts (i.castAdd b) = _
    rw [joinVec,Fin.addCases_left]
  rw [eq,substId]

omit [Decl E E] in
theorem branchInst (as : Fin p → Ty E n) (ts : Fin b → Ty E n)
    (T : Ty E (p+b)) :
    substTy (joinVec tvar ts) (substTy (upTy as b) T) = substTy (joinVec as ts) T := by
  rw [substComp]
  congr 1
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [upTy,joinVec,Fin.addCases_left]
    exact dropWeak ts _
  | right i =>
    simp only [upTy,joinVec,Fin.addCases_right]
    change joinVec tvar ts (i.natAdd n) = _
    rw [joinVec,Fin.addCases_right]

include g in
theorem branchMaps [SubstRules D] (ok : Derives D (.valid Γ))
    (args : Arguments D Γ s (joinVec as ts) gs xs)
    (inc : SubstRules.stores D (branchEnv Γ s as) Γ (joinVec tvar ts)) :
    Maps (fun Γ e A => Derives D (.has Γ e A)) D (branchEnv Γ s as) Γ
      (joinVec tvar ts) (joinVec cvar gs) (joinVec var xs) := by
  let Ξ := block Γ s.locals (fun j => (s.eqs j).map (substTy (upTy as b)))
    (fun j => substTy (upTy as b) (s.fields j))
  change Maps _ _ Ξ _ _ _ _
  unfold Ξ
  refine ⟨inc,ok,?_,?_,?_⟩
  · intro i
    rw [blockTypes]
    cases i using Fin.addCases with
    | left i => simp only [joinVec,Fin.addCases_left]; exact kindVar ok i
    | right i =>
      have k := args.1 (i.natAdd p)
      simp only [joinVec,Fin.addCases_right] at k ⊢
      exact k
  · intro i
    rw [blockCos]
    cases i using Fin.addCases with
    | left i =>
      simp only [joinVec,Fin.addCases_left,Eqn.map]
      erw [dropWeak,dropWeak]; exact coVar ok i
    | right i =>
      simp only [joinVec,Fin.addCases_right,Eqn.map]
      erw [branchInst,branchInst]; exact args.2.1 i
  · intro i
    rw [blockTerms]
    cases i using Fin.addCases with
    | left i =>
      simp only [joinVec,Fin.addCases_left]
      erw [dropWeak]; exact varHas ok i
    | right i =>
      simp only [joinVec,Fin.addCases_right]
      erw [branchInst]; exact args.2.2 i

end

variable {g : Parameter baseSyntax} {n u m p : Nat} {Γ : Env baseSyntax n u m}
  {as : Fin p → Ty baseSyntax n} {A : Ty baseSyntax n}

theorem iotaPreserves {z} {ks : Alternatives z} {b c d : Fin z → Nat} {i : Fin z}
    {ts : Fin (b i) → Ty baseSyntax n} {gs : Fin (c i) → Co baseSyntax n u}
    {xs : Fin (d i) → Tm baseSyntax n u m} {rhs : ∀ j, Tm baseSyntax (n+b j) (u+c j) (m+d j)}
    {B} (h : Holds g (.has Γ (cases ks b c d A (con (ks.val i) (joinVec as ts) gs xs) rhs) B)) :
    Holds g (.has Γ (subst (joinVec tvar ts) (joinVec cvar gs) (joinVec var xs) (rhs i)) B) := by
  obtain ⟨rfl,k,_,_,_,_,_,scrut,branches⟩ := casesInv h
  obtain ⟨_,decl,body⟩ := branches i
  obtain ⟨_,e,vs,eq,args⟩ := conExact decl scrut
  cases eq_of_heq (ofFn_inj (e.trans eq)).2
  obtain ⟨_,ok,ty,co,tm⟩ := branchMaps (validOfKind k) args trivial
  simpa only [dropWeak] using termSubst body ok ty co tm

end Languages.SystemFC.Base
