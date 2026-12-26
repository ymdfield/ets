import Languages.SystemFC.Safety.Constructors.LiftUnique
import Languages.SystemFC.Safety.Constructors.Constructor

/-! Lemma 33. Each variable maps to an unsubstituted variable or evidence at the specified role.
For applications of type constants lift the whole argument sequence according to declared
roles. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Role Kind
variable {E : Syntax} [Decl E E] {D : IC (Judgment E)} {g : Parameter E} {n u m p v w l : Nat}
  {Γ : Env E n u m} {Δ : Env E p v w}
  {Ω : Fin p → Option Role} {σ : Fin p → Fin n ⊕ Co E n u}
  {xs ys : Fin p → Ty E n} {r s : Role} {t : Ty E p} {k : Kind}

omit [Decl E E] in
def LiftImages (D : IC (Judgment E)) (Γ : Env E n u m) (Ω : Fin p → Option Role)
    (σ : Fin p → Fin n ⊕ Co E n u) (xs ys : Fin p → Ty E n) :=
  ∀ i, match σ i with
  | .inl j => xs i = tvar j ∧ ys i = tvar j
  | .inr γ => ∃ r, Ω i = some r ∧ Derives D (.coEq Γ γ r (xs i) (ys i))

def Lifted (g : Parameter E) (D : IC (Judgment E)) (Γ : Env E n u m)
    (σ : Fin p → Fin n ⊕ Co E n u) (xs ys : Fin p → Ty E n)
    (t : Ty E p) (r : Role) :=
  ∃ γ, Lift g (Derives D) Γ σ t r γ ∧ Derives D (.coEq Γ γ r (substTy xs t) (substTy ys t))

theorem Lifted.typed [StaticFacts D g] {γ} (a : Lifted g D Γ σ xs ys t r) (h : Lift g (Derives D) Γ σ t r γ) :
    Derives D (.coEq Γ γ r (substTy xs t) (substTy ys t)) := by
  obtain ⟨_,l,d⟩ := a
  cases liftUnique l h; exact d

variable [CoreRules D g]

theorem Lifted.args {h} {ts : Fin l → Ty E p} {rs : Fin l → Role}
    (a : Lifted g D Γ σ xs ys (tyApps h ts) R) (roles : rolesAt g h rs) :
    ∀ i, Lifted g D Γ σ xs ys (ts i) (rs i) := by
  obtain ⟨γ,step,co⟩ := a
  obtain ⟨cs,rfl,args⟩ := atPrefix roles step
  rw [substApps,substApps] at co
  replace co := CoreRules.invert co (fun bad => bad)
  generalize eq : tyConCo l h cs = δ at co
  generalize e : tyApps h (fun i => substTy xs (ts i)) = x at co
  generalize d : tyApps h (fun i => substTy ys (ts i)) = y at co
  generalize R = r at co
  obtain ⟨⟨rule,sh⟩,ps⟩ := co
  cases rule <;> rcases sh with ⟨ee⟩ <;> cases ee <;> try cases eq
  cases (Tree.node.inj eq).1
  have children := eq_of_heq (Tree.node.inj eq).2
  cases unScope (congrFun children (.inl ()))
  cases funext (fun i => unScope (congrFun children (.inr i)))
  cases (appsEq e).2
  cases (appsEq d).2
  rename_i roles'
  cases rolesUnique roles roles'
  exact fun i => ⟨_,args i,ps (.inr i)⟩

private theorem liftSpine {h} {ts : Fin l → Ty E p} {rs : Fin l → Role}
    (roles : rolesAt g h rs) (a : Derives D (.kind Γ (substTy xs (tyApps h ts)) k))
    (b : Derives D (.kind Γ (substTy ys (tyApps h ts)) k))
    (args : ∀ i, Lifted g D Γ σ xs ys (ts i) (rs i)) :
    Lifted g D Γ σ xs ys (tyApps h ts) R := by
  obtain ⟨cs,hs⟩ := Classical.axiomOfChoice args
  refine ⟨_,.tyConstApp roles (fun i => (hs i).1),?_⟩
  simp only [substApps] at a b ⊢
  exact coTyCon roles a b (fun i => (hs i).2)

private theorem liftApp {a b : Ty E p} (nr : r ≠ P)
    (l : Derives D (.kind Γ (substTy xs (tyapp a b)) k))
    (d : Derives D (.kind Γ (substTy ys (tyapp a b)) k))
    (f : Lifted g D Γ σ xs ys a r) (arg : ∀ s, Lifted g D Γ σ xs ys b s) :
    Lifted g D Γ σ xs ys (tyapp a b) r := by
  by_cases h : r = R ∧ tyConstPrefix g (tyapp a b)
  · obtain ⟨rfl,(_ | j),h,ts,rs,e,roles⟩ := h
    · cases e
    rw [e] at l d ⊢
    rw [appsSucc] at e
    obtain ⟨rfl,rfl⟩ := appInj e
    exact liftSpine roles l d (Fin.lastCases (arg _) (f.args (rolesInit roles)))
  obtain ⟨_,hf,cf⟩ := f
  obtain ⟨_,hb,cb⟩ := arg N
  refine ⟨_,.ap (fun e => (nr e).elim) (fun e u => h ⟨e,u⟩) hf hb,?_⟩
  simp only [substApp] at l d ⊢
  exact coApp cf cb l d

private theorem liftVar [StaticFacts D g] (images : LiftImages D Γ Ω σ xs ys) (i : Fin p)
    (role : ∃ s, Ω i = some s ∧ s.Subrole r) (nr : r ≠ P)
    (a : Derives D (.kind Γ (xs i) k)) : Lifted g D Γ σ xs ys (tvar i) r := by
  obtain ⟨s,eq,le⟩ := role
  specialize images i
  unfold Lifted
  change ∃ γ, Lift g (Derives D) Γ σ (tvar i) r γ ∧ Derives D (.coEq Γ γ r (xs i) (ys i))
  generalize e : σ i = x at images
  cases x with
  | inl j =>
    obtain ⟨x,y⟩ := images
    rw [x,y]; rw [x] at a
    cases r with
    | P => exact (nr rfl).elim
    | N => exact ⟨_,.unmappedN i e,coRefl a⟩
    | R => exact ⟨_,.unmappedR i e,coSub (coRefl a)⟩
  | inr γ =>
    obtain ⟨s',eq',co⟩ := images
    cases eq.symm.trans eq'
    by_cases same : s = r
    · subst s; exact ⟨_,.variableAt i (fun e => (nr e).elim) e co,co⟩
    rcases le with e' | h | h
    · subst s
      cases r with
      | N => exact (same rfl).elim
      | P => exact (nr rfl).elim
      | R =>
        refine ⟨_,.subVar i e ?_,coSub co⟩
        rintro ⟨_,_,h⟩; cases (StaticFacts.coUnique co h).1
    · exact (nr h).elim
    · exact (same h).elim

include g in
private theorem kindFamilyInv {f : Symbol (.family l)} {ts : Fin l → Ty E p}
    (h : Derives D (.kind Δ (family f ts) k)) : ∀ i, ∃ k, Derives D (.kind Δ (ts i) k) := by
  replace h := CoreRules.invert h (fun bad => bad)
  generalize e : family f ts = t at h
  obtain ⟨⟨rule,s⟩,ps⟩ := h
  cases rule <;> rcases s with ⟨eq⟩ <;> cases eq <;> try cases e
  cases (Tree.node.inj e).1
  cases familyInj e
  exact fun i => ⟨_,ps (.inr i)⟩

private theorem liftNonPh (images : LiftImages D Γ Ω σ xs ys)
    (a : Derives D (.kind Γ (substTy xs t) k)) (b : Derives D (.kind Γ (substTy ys t) k))
    (h : s ≠ P → Lifted g D Γ σ xs ys t s) : Lifted g D Γ σ xs ys t s := by
  by_cases ph : s = P
  · subst s
    refine ⟨_,.ph ?_,coPhantom a b⟩
    intro i
    specialize images i
    generalize σ i = z at images ⊢
    cases z with
    | inl => exact images
    | inr => obtain ⟨_,_,co⟩ := images; exact ⟨_,co⟩
  · exact h ph

theorem liftExists [StaticFacts D g] [KindRules D] [SubstRules D] (inc : Supports Δ Γ)
    (role : Derives D (.roleOf Ω t r)) (ty : Derives D (.kind Δ t k))
    (ok : Derives D (.valid Γ)) (x : ∀ i, Derives D (.kind Γ (xs i) (Δ.types i)))
    (y : ∀ i, Derives D (.kind Γ (ys i) (Δ.types i)))
    (images : LiftImages D Γ Ω σ xs ys) (le : r.Subrole s) :
    Lifted g D Γ σ xs ys t s := by
  let motive : Judgment E → Prop
    | @Judgment.roleOf _ p Ω t r =>
      ∀ {n u m v w} {Γ : Env E n u m} {Δ : Env E p v w}
        {σ xs ys k s}, Derives D (.kind Δ t k) → Supports Δ Γ → Derives D (.valid Γ) →
        (∀ i, Derives D (.kind Γ (xs i) (Δ.types i))) →
        (∀ i, Derives D (.kind Γ (ys i) (Δ.types i))) →
        LiftImages D Γ Ω σ xs ys → r.Subrole s → Lifted g D Γ σ xs ys t s
    | _ => True
  suffices cases : IC.Cases D D motive from
    cases.derive role ty inc ok x y images le
  refine StaticFacts.cases ?_ (by intro j ext; cases j <;> first | exact True.intro | exact False.elim ext)
  rintro j ⟨rule,sh⟩ ps ih
  clear ps
  cases rule <;> rcases sh with ⟨eq⟩ <;> cases eq <;> try exact True.intro
  all_goals
    intro n u m v w Γ Δ σ xs ys k s ty inc ok x y images le
    have a := KindRules.subst ty ok inc x
    have b := KindRules.subst ty ok inc y
    refine liftNonPh images a b ?_
    intro ph
  case rolePhantom =>
    rcases le with h | h | h
    · cases h
    · exact (ph h).elim
    · exact (ph h.symm).elim
  case roleVar =>
    rename_i i r cond
    obtain ⟨_,eq,l⟩ := cond
    exact liftVar images i ⟨_,eq,l.trans le⟩ ph a
  case roleConst =>
    rename_i h
    cases s with
    | P => exact (ph rfl).elim
    | N =>
      refine ⟨_,.tyConst,?_⟩
      simp only [substConstant] at a ⊢; exact coRefl a
    | R =>
      obtain ⟨rs,decl⟩ := kindConstInv ty
      exact liftSpine (h := h) (ts := Fin.elim0) (rs := Fin.elim0) ⟨_,rs,decl⟩ a b (fun i => nomatch i)
  case roleTyCon =>
    rename_i roles
    have e : R = s := le.resolve_left (by intro h; cases h) |>.resolve_left ph
    subst s
    apply liftSpine roles a b
    intro i
    obtain ⟨_,t,_⟩ := (kindAppsUnique ty ty).2 i
    exact ih i t inc ok x y images (.inr (.inr rfl))
  case roleApp =>
    obtain ⟨_,f,arg⟩ := kindAppInv ty
    exact liftApp ph a b (ih (0 : Fin 2) f inc ok x y images le)
      (fun _ => ih (1 : Fin 2) arg inc ok x y images (.inl rfl))
  case roleAll =>
    rename_i Ω l t r
    have sub := (kindAllInv ty).2
    have img : LiftImages D (.ty Γ l) (snoc Ω (some N))
        (snoc (fun i => Sum.map Fin.castSucc (renameCo Fin.castSucc id) (σ i)) (.inl (Fin.last n)))
        (up xs) (up ys) := by
      intro i
      cases i using Fin.lastCases with
      | last => simp [snoc_last,up]
      | cast i =>
        specialize images i
        simp only [snoc_castSucc,up]
        generalize σ i = z at images ⊢
        cases z with
        | inl =>
          obtain ⟨a,b⟩ := images
          rw [a,b]; exact ⟨rfl,rfl⟩
        | inr =>
          obtain ⟨_,eq,d⟩ := images
          exact ⟨_,eq,SubstRules.coRename d (validTy ok l) (fun _ t _ _ _ => (t ..).mpr) Fin.castSucc id (fun i => snoc_castSucc _ _ i)
            (fun _ => rfl)⟩
    have inc' : Supports (Δ.ty l) (Γ.ty l) := fun P t c x a h =>
      (t ..).mpr (inc P t c x a ((t ..).mp h))
    obtain ⟨_,step,d⟩ := ih (0 : Fin 1) sub inc' (validTy ok l) (upKinds ok x l) (upKinds ok y l) img le
    refine ⟨_,.forallTy (fun e => (ph e).elim) step,?_⟩
    simp only [substAll] at a b ⊢
    exact coAll d (kindAllInv a).2 (kindAllInv b).2
  case roleFam =>
    rename_i f ts r
    have each (i) : Lifted g D Γ σ xs ys (ts i) N := by
      obtain ⟨_,t⟩ := kindFamilyInv ty i
      exact ih i t inc ok x y images (.inl rfl)
    obtain ⟨cs,h⟩ := Classical.axiomOfChoice each
    simp only [substFamily] at a b
    have d := coFamily a b (fun i => (h i).2)
    unfold Lifted
    rw [substFamily,substFamily]
    cases s with
    | P => exact (ph rfl).elim
    | N => exact ⟨_,.fam (fun i => (h i).1),d⟩
    | R => exact ⟨_,.famR (fun i => (h i).1),coSub d⟩

end Languages.SystemFC.Base
