import Languages.SystemFC.Safety.Rewriting.Patterns
import ExtensibleTypeSystem.Libraries.Diamond

/-! Lemmas 38 and 43. Join axiom rewriting and parallel argument rewriting using left-linear
patterns for type families and declared role sequences for newtypes. -/
namespace Languages.SystemFC
open ETS ETS.Binding Base Role

variable {E : Syntax} [Decl E E]
variable {g : Parameter E} {n m p : Nat} {r : Role} {a b c : Ty E n}
  {t : Ty E p} {σ τ : Fin p → Ty E n}

theorem TypeRed.nominalSubst (atomic : ∀ a : E.Op .ty, (E.children a).1 → False)
    (t : Ty E p) (h : ∀ i, TypeRed g (σ i) N (τ i)) :
    TypeRed g (substTy σ t) N (substTy τ t) := by
  revert n
  refine tyInduction (fun {p} t => ∀ {n} {σ τ : Fin p → Ty E n},
    (∀ i, TypeRed g (σ i) N (τ i)) → TypeRed g (substTy σ t) N (substTy τ t))
    ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro _ i _ _ _ h; exact h i
  · intros; rw [substConstant,substConstant]; exact .refl
  · intro _ a b l r _ _ _ h
    rw [substApp,substApp]; exact .app (l h) (r h)
  · intro _ k a ih _ _ _ h
    rw [substAll,substAll]
    apply TypeRed.forallTy
    apply ih
    intro i
    cases i using Fin.lastCases with
    | last => rw [up,up,snoc_last,snoc_last]; exact .refl
    | cast i => rw [up,up,snoc_castSucc,snoc_castSucc]; exact (h i).rename _
  · intro _ _ _ _ ih _ _ _ h
    rw [substFamily,substFamily]
    exact .tyFam fun i => ih i h
  · intro _ a cs _ σ τ _
    have e : substTy σ (.node (.inr (.inr a)) cs) = substTy τ (.node (.inr (.inr a)) cs) := by
      unfold substTy Visibility.subst
      erw [Signature.Action.run_node,Signature.Action.run_node]
      congr 1
      funext i
      exact (atomic a i).elim
    rw [e]; exact .refl

def RoleRed (g : Parameter E) : Judgment E → Prop
    | @Judgment.roleOf _ p Ω t r => ∀ {n} {σ τ : Fin p → Ty E n},
      (∀ i s, Ω i = some s → TypeRed g (σ i) s (τ i)) →
        TypeRed g (substTy σ t) r (substTy τ t)
    | _ => True

theorem roleRedCases {D : IC (Judgment E)} :
    IC.Cases D (IC.collect (typing (env := g))) (RoleRed g) := by
  rintro j ⟨rule,s⟩ ps ih
  clear ps
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals intro m ρ υ steps
  case roleVar =>
    rename_i cond
    obtain ⟨s,atVar,le⟩ := cond
    exact (steps _ s atVar).weaken le
  case roleTyCon =>
    rename_i roles
    rw [substApps,substApps]; exact .tyCon roles (fun i => ih i steps)
  case roleConst => rw [substConstant,substConstant]; exact .refl
  case roleApp =>
    rw [substApp,substApp]
    exact .app (ih (0 : Fin 2) steps) (ih (1 : Fin 2) steps)
  case roleAll =>
    rw [substAll,substAll]
    apply TypeRed.forallTy
    refine ih (0 : Fin 1) ?_
    intro i s e
    cases i using Fin.lastCases with
    | last => rw [up,up,snoc_last,snoc_last]; exact .refl
    | cast i =>
      erw [snoc_castSucc] at e
      rw [up,up,snoc_castSucc,snoc_castSucc]; exact (steps i s e).rename _
  case roleFam => rw [substFamily,substFamily]; exact .tyFam fun i => ih i steps
  case rolePhantom => exact .phantom

/-- Extension conditions for confluence. New type nodes are atoms, and newtype right-hand sides
preserve parallel substitution at the declared roles. -/
def RewriteReady (g : Parameter E) :=
  (∀ a : E.Op .ty, (E.children a).1 → False) ∧
  ∀ i k rs, g.nt i = some (k,rs) →
    ∃ (p : Nat) (a : Symbol (.axiomName p)) (ks : Fin p → Kind) (q : Eqn E p) (ρ : Fin p → Role),
      g.axioms a = some (ks,q) ∧ DefinesNewtype q i ∧ List.ofFn ρ = rs ∧
        RoleRed g (.roleOf (some ∘ ρ) q.rhs R)

theorem rewriteReady {D : IC (Judgment E)} (wf : WellFormed g (Derives D))
    (atomic : ∀ a : E.Op .ty, (E.children a).1 → False)
    (roles : IC.Cases D D (RoleRed g)) : RewriteReady g := by
  refine ⟨atomic,?_⟩
  intro i k rs nt
  obtain ⟨p,a,ks,q,ρ,h,d,e,r⟩ := wf.2.2 i k rs nt
  exact ⟨p,a,ks,q,ρ,h,d,e,roles.derive r⟩

namespace Base
variable (wf : RewriteReady g) (good : GoodAxioms g)

/-- For the last argument of Red_App weaken nominal rewriting to the declared role. -/
theorem appSpine {h : TyConst E} {rs : Fin p → Role}
    {xs : Fin p → Ty E n} {x y : Ty E n}
    (good : GoodAxioms g) (roles : rolesAt g h rs)
    (e : tyApps h xs = tyapp a x) (l : TypeRed g a R b) (d : TypeRed g x N y) :
    ∃ ys : Fin p → Ty E n, tyapp b y = tyApps h ys ∧
      ∀ i, TypeRed g (xs i) (rs i) (ys i) := by
  cases p with
  | zero => cases e
  | succ p =>
    rw [appsSucc] at e
    obtain ⟨rfl,rfl⟩ := appInj e
    have strict : ∀ j k ss, h = newTy j → g.nt j = some (k,ss) → p < ss.length := by
      rintro j k ss rfl nt
      obtain ⟨k',rest,eq⟩ := roles
      change g.nt j = _ at eq
      cases nt.symm.trans eq
      simp only [List.length_append,List.length_ofFn]; omega
    obtain ⟨ys,rfl,steps⟩ := l.spine good strict
    refine ⟨snoc ys y,?_,?_⟩
    · rw [appsSucc,snoc_last]; simp only [snoc_castSucc]
    · intro i
      cases i using Fin.lastCases with
      | last => rw [snoc_last]; exact d.weaken (.inl rfl)
      | cast i => rw [snoc_castSucc]; exact steps _ (rolesInit roles) i

include wf good

private theorem newtypeRole {ks} {q : Eqn E p} {i : Symbol (.axiomName p)}
    {j k rs} (decl : g.axioms i = some (ks,q)) (nt : g.nt j = some (k,rs))
    (defn : DefinesNewtype q j) :
    ∃ ρ : Fin p → Role, rolesAt g (newTy j) ρ ∧ RoleRed g (.roleOf (some ∘ ρ) q.rhs R) := by
  obtain ⟨p',i',ks',q',ρ,decl',defn',roles,checked⟩ := wf.2 j k rs nt
  rcases good.1 _ _ _ _ decl with ⟨j',_,_,_,d,_,unique⟩ | ⟨_,_,_,_,_,r,_⟩
  · have eq := (appsEq (defn.1.symm.trans d.1)).1
    cases eq
    cases unique _ _ _ _ decl' defn'
    cases decl.symm.trans decl'
    exact ⟨ρ,⟨k,[],by rw [List.append_nil,roles]; exact nt⟩,checked⟩
  · cases defn.2.symm.trans r

omit wf [Decl E E] in
private theorem sameAxiom {ks ks' q q'} {i : Symbol (.axiomName p)} {j : Symbol (.axiomName m)}
    (decl : g.axioms i = some (ks,q)) (decl' : g.axioms j = some (ks',q'))
    {υ : Fin m → Ty E n} (eq : substTy σ q.lhs = substTy υ q'.lhs) :
    substTy σ q.rhs = substTy υ q'.rhs := by
  rcases good.1 _ _ _ _ decl with ⟨h,_,_,_,d,_,unique⟩ | ⟨_,_,_,_,fam,nom,_⟩
  · rw [d.1,substApps] at eq
    rcases good.1 _ _ _ _ decl' with ⟨h',_,_,_,d',_,_⟩ | ⟨_,_,_,_,fam,_⟩
    · rw [d'.1,substApps] at eq
      obtain ⟨heads,rfl,he⟩ := appsInj eq
      cases heads
      cases unique _ _ _ _ decl' d'
      cases decl.symm.trans decl'
      have same : σ = υ := eq_of_heq he
      rw [same]
    · rw [fam,substFamily] at eq; exact (familyNeApps eq.symm).elim
  · rcases good.1 _ _ _ _ decl' with ⟨_,_,_,_,d',_⟩ | ⟨_,_,_,_,_,nom',_⟩
    · rw [fam,substFamily,d'.1,substApps] at eq; exact (familyNeApps eq).elim
    · exact good.2 _ _ _ _ _ _ _ _ decl decl' nom nom' _ _ _ eq

private theorem axDiamond {ks q} {i : Symbol (.axiomName p)}
    (decl : g.axioms i = some (ks,q)) (le : q.r.Subrole r)
    (other : TypeRed g (substTy σ q.lhs) r b) :
    ∃ w, TypeRed g (substTy σ q.rhs) r w ∧ TypeRed g b r w := by
  by_cases ph : r = P
  · subst r; exact ⟨_,.refl,.phantom⟩
  rcases good.1 _ _ _ _ decl with ⟨j,k,rs,nt,d,_,_⟩ | ⟨m,f,ts,count,fam,nom,pats,lin⟩
  · have rr : r = R := by
      rw [d.2] at le
      rcases le with e | e | e
      · cases e
      · exact (ph e).elim
      · exact e.symm
    subst r
    obtain ⟨ρ,roles,checked⟩ := newtypeRole wf good decl nt d
    have src (θ : Fin p → Ty E n) : substTy θ q.lhs = tyApps (newTy j) θ := by
      rw [d.1,substApps]; rfl
    have meet (ys : Fin p → Ty E n) (steps : ∀ i, TypeRed g (σ i) (ρ i) (ys i)) :
        ∃ w, TypeRed g (substTy σ q.rhs) R w ∧ TypeRed g (tyApps (newTy j) ys) R w := by
      refine ⟨substTy ys q.rhs,checked ?_,?_⟩
      · intro i s eq; cases eq; exact steps i
      · rw [← src]; exact .ax _ decl le
    generalize eq : substTy σ q.lhs = a at other
    cases other with
    | refl => exact ⟨_,.refl,eq ▸ TypeRed.ax σ decl le⟩
    | ax υ decl' => rw [sameAxiom good decl decl' eq]; exact ⟨_,.refl,.refl⟩
    | app l x =>
      rw [src] at eq
      obtain ⟨ys,ey,steps⟩ := appSpine good roles eq l x
      rw [ey]; exact meet ys steps
    | tyCon roles' args =>
      rw [src] at eq
      obtain ⟨rfl,rfl,he⟩ := appsInj eq
      cases he
      cases rolesUnique roles roles'
      exact meet _ args
    | tyFam => rw [src] at eq; exact (familyNeApps eq.symm).elim
    | forallTy => rw [src] at eq; exact (allNeApps eq.symm).elim
  · have src (θ : Fin p → Ty E n) :
        substTy θ q.lhs = family f (fun i => substTy θ (ts i)) := by rw [fam,substFamily]
    generalize eq : substTy σ q.lhs = a at other
    cases other with
    | refl => exact ⟨_,.refl,eq ▸ TypeRed.ax σ decl le⟩
    | ax υ decl' => rw [sameAxiom good decl decl' eq]; exact ⟨_,.refl,.refl⟩
    | app | forallTy => rw [src] at eq; cases eq
    | tyCon => rw [src] at eq; exact (familyNeApps eq).elim
    | phantom => exact (ph rfl).elim
    | tyFam args =>
      rw [src] at eq
      cases (Tree.node.inj eq).1
      cases familyInj eq
      obtain ⟨τ,steps,ey⟩ := Pattern.pullVec good pats lin args
      refine ⟨substTy τ q.rhs,(TypeRed.nominalSubst wf.1 _ steps).weaken (.inl rfl),?_⟩
      rw [ey,← src]; exact .ax _ decl le

omit wf good [Decl E E] in
private theorem spineInduction (P : ∀ {n}, Ty E n → Prop)
    (step : ∀ {n} (t : Ty E n),
      (∀ a b, t = tyapp a b → P a ∧ P b) →
      (∀ k a, t = all k a → P a) →
      (∀ p (f : Symbol (.family p)) xs, t = family f xs → ∀ i, P (xs i)) →
      (∀ p h (xs : Fin p → Ty E n), t = tyApps h xs → ∀ i, P (xs i)) → P t)
    (t : Ty E n) : P t := by
  let args {n} (t : Ty E n) :=
    ∀ p h (xs : Fin p → Ty E n), t = tyApps h xs → ∀ i, P (xs i)
  have build {n} (t : Ty E n)
      (ap : ∀ a b, t = tyapp a b → (P a ∧ args a) ∧ P b)
      (bind : ∀ k a, t = all k a → P a)
      (fam : ∀ p (f : Symbol (.family p)) xs, t = family f xs → ∀ i, P (xs i)) :
      P t ∧ args t := by
    have allArgs : args t := by
      rintro (_ | p) h xs eq i
      · nomatch i
      rw [appsSucc] at eq
      obtain ⟨⟨_,init⟩,last⟩ := ap _ _ eq
      exact Fin.lastCases last (init _ _ _ rfl) i
    exact ⟨step t (fun a b e => ⟨(ap a b e).1.1,(ap a b e).2⟩) bind fam allArgs,allArgs⟩
  suffices P t ∧ args t from this.1
  refine tyInduction (fun a => P a ∧ args a) ?_ ?_ ?_ ?_ ?_ ?_ t
  · intros; apply build <;> first | intro _ _ e; cases e | intro _ _ _ e; cases e
  · intros; apply build <;> first | intro _ _ e; cases e | intro _ _ _ e; cases e
  · intro _ a b ha hb
    apply build
    · intro u v e; obtain ⟨rfl,rfl⟩ := appInj e; exact ⟨ha,hb.1⟩
    · intro _ _ e; cases e
    · intro _ _ _ e; cases e
  · intro _ k a ha
    apply build
    · intro _ _ e; cases e
    · intro l b e; obtain ⟨rfl,rfl⟩ := allInj e; exact ha.1
    · intro _ _ _ e; cases e
  · intro _ _ f xs hs
    apply build
    · intro _ _ e; cases e
    · intro _ _ e; cases e
    · intro _ _ ys e i
      cases (Tree.node.inj e).1
      cases familyInj e
      exact (hs i).1
  · intros; apply build <;> first | intro _ _ e; cases e | intro _ _ _ e; cases e

private theorem conDiamond {h : TyConst E} {xs ys : Fin p → Ty E n}
    {rs : Fin p → Role} (roles : rolesAt g h rs) (l : ∀ i, TypeRed g (xs i) (rs i) (ys i))
    (ih : ∀ i, ∀ {r y z}, TypeRed g (xs i) r y → TypeRed g (xs i) r z →
      ∃ w, TypeRed g y r w ∧ TypeRed g z r w)
    (other : TypeRed g (tyApps h xs) R c) :
    ∃ w, TypeRed g (tyApps h ys) R w ∧ TypeRed g c R w := by
  have meet (zs : Fin p → Ty E n) (r : ∀ i, TypeRed g (xs i) (rs i) (zs i)) :
      ∃ w, TypeRed g (tyApps h ys) R w ∧ TypeRed g (tyApps h zs) R w := by
    obtain ⟨ws,steps⟩ := Classical.axiomOfChoice (fun i => ih i (l i) (r i))
    exact ⟨tyApps h ws,.tyCon roles (fun i => (steps i).1),.tyCon roles (fun i => (steps i).2)⟩
  generalize e : tyApps h xs = x at other
  cases other with
  | refl => exact ⟨_,.refl,e ▸ TypeRed.tyCon roles l⟩
  | ax σ decl le =>
    have left := TypeRed.tyCon roles l
    rw [e] at left
    obtain ⟨w,r,s⟩ := axDiamond wf good decl le left
    exact ⟨w,s,r⟩
  | app f x =>
    obtain ⟨zs,eq,r⟩ := appSpine good roles e f x
    rw [eq]; exact meet zs r
  | tyCon roles' r =>
    obtain ⟨rfl,rfl,he⟩ := appsInj e
    cases he
    cases rolesUnique roles roles'
    exact meet _ r
  | forallTy => exact (allNeApps e.symm).elim
  | tyFam => exact (familyNeApps e.symm).elim

/-- Lemma 43. Since type constant argument roles differ from those of ordinary application,
extract induction hypotheses for every argument of a type application. -/
theorem localDiamond (l : TypeRed g a r b) (d : TypeRed g a r c) :
    ∃ w, TypeRed g b r w ∧ TypeRed g c r w := by
  let P {n} (x : Ty E n) := ∀ {r y z}, TypeRed g x r y → TypeRed g x r z →
    ∃ w, TypeRed g y r w ∧ TypeRed g z r w
  suffices P a from this l d
  refine spineInduction (@P) ?_ a
  intro n x ap bind fam spine r y z left right
  cases left with
  | refl => exact ⟨_,right,.refl⟩
  | phantom => exact ⟨_,.refl,.phantom⟩
  | ax σ decl le => exact axDiamond wf good decl le right
  | tyCon roles args => exact conDiamond wf good roles args (spine _ _ _ rfl) right
  | forallTy h =>
    by_cases ph : r = Role.P
    · subst r; exact ⟨_,.refl,.phantom⟩
    obtain ⟨_,rfl,s⟩ := right.forallInv good ph
    obtain ⟨_,u,v⟩ := bind _ _ rfl h s
    exact ⟨_,.forallTy u,.forallTy v⟩
  | @app _ a r b x y f arg =>
    generalize e : tyapp a x = t at right
    cases right with
    | refl => exact ⟨_,.refl,e ▸ TypeRed.app f arg⟩
    | phantom => exact ⟨_,.refl,.phantom⟩
    | app f' arg' =>
      obtain ⟨rfl,rfl⟩ := appInj e
      obtain ⟨hf,hx⟩ := ap _ _ rfl
      obtain ⟨_,l₁,r₁⟩ := hf f f'
      obtain ⟨_,l₂,r₂⟩ := hx arg arg'
      exact ⟨_,.app l₁ l₂,.app r₁ r₂⟩
    | ax σ decl le =>
      obtain ⟨w,u,v⟩ := axDiamond wf good decl le (e ▸ TypeRed.app f arg)
      exact ⟨w,v,u⟩
    | tyCon roles steps =>
      obtain ⟨w,u,v⟩ := conDiamond wf good roles steps (spine _ _ _ e) (e ▸ TypeRed.app f arg)
      exact ⟨w,v,u⟩
    | forallTy | tyFam => cases e
  | @tyFam p _ r xs ys f args =>
    generalize e : family f xs = t at right
    cases right with
    | refl => exact ⟨_,.refl,e ▸ TypeRed.tyFam args⟩
    | phantom => exact ⟨_,.refl,.phantom⟩
    | app | forallTy => cases e
    | tyCon => exact (familyNeApps e).elim
    | ax σ decl le =>
      obtain ⟨w,u,v⟩ := axDiamond wf good decl le (e ▸ TypeRed.tyFam args)
      exact ⟨w,v,u⟩
    | tyFam steps =>
      cases (Tree.node.inj e).1
      cases familyInj e
      obtain ⟨ws,h⟩ := Classical.axiomOfChoice (fun i => fam _ _ _ rfl i (args i) (steps i))
      exact ⟨family f ws,.tyFam (fun i => (h i).1),.tyFam (fun i => (h i).2)⟩

end Base

/-- Lemma 44. The reflexive transitive closure of parallel type rewriting is confluent. -/
theorem TypeRedSteps.confluence (wf : RewriteReady g) (good : GoodAxioms g)
    (ab : TypeRedSteps g a r b) (ac : TypeRedSteps g a r c) : TypeJoin g b r c := by
  obtain ⟨w,bw,cw⟩ := diamond_transGen (r := fun x y => TypeRed g x r y)
    (fun ⦃_ _ _⦄ => localDiamond wf good) ab.chain ac.chain
  exact ⟨w,.inr bw,.inr cw⟩

theorem TypeJoin.trans (wf : RewriteReady g) (good : GoodAxioms g)
    (ab : TypeJoin g a r b) (bc : TypeJoin g b r c) : TypeJoin g a r c := by
  obtain ⟨x,ax,bx⟩ := ab
  obtain ⟨y,by',cy⟩ := bc
  obtain ⟨z,xz,yz⟩ := bx.confluence wf good by'
  exact ⟨z,ax.trans xz,cy.trans yz⟩

end Languages.SystemFC
