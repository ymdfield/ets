import Languages.SystemFC.Safety.Typing.Inversion

/-! FC introduction rules for substitution and preservation. Projections require conditions on
constants after composition. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Kind Role
variable {E : Syntax} [Decl E E] {rules : IC (Judgment E)} {g : Parameter E} [CoreRules rules g]
  {n u m b : Nat} {Γ : Env E n u m} {e x : Tm E n u m}
  {A B : Ty E n} {γ : Co E n u} {r : Role}
include g

theorem CoreRules.apply {j} (s : (IC.collect (typing (env := g))).Shape j)
    (ps : ∀ i, Derives rules ((IC.collect (typing (env := g))).next s i)) : Derives rules j :=
  CoreRules.intro ⟨s,ps⟩

theorem appHas (f : Derives rules (.has Γ e (fn A B))) (a : Derives rules (.has Γ x A)) :
    Derives rules (.has Γ (app e x) B) :=
  CoreRules.apply ⟨.tmApp _ _ _ Γ e x B A,⟨rfl⟩⟩ (Fin.cases f (Fin.cases a (fun i => nomatch i)))

theorem tabsHas {k} {b : Tm E (n+1) u m} {T}
    (h : Derives rules (.has (.ty Γ k) b T)) : Derives rules (.has Γ (tabs k b) (all k T)) :=
  CoreRules.apply ⟨.tmTAbs _ _ _ Γ k b T,⟨rfl⟩⟩ (Fin.cases h (fun i => nomatch i))

theorem tappHas {k T} (f : Derives rules (.has Γ e (all k T))) (a : Derives rules (.kind Γ A k)) :
    Derives rules (.has Γ (tapp e A) (substTy (snoc tvar A) T)) :=
  CoreRules.apply ⟨.tmTApp _ _ _ Γ e A T k,⟨rfl⟩⟩ (Fin.cases f (Fin.cases a (fun i => nomatch i)))

theorem cappHas {k r C D} (f : Derives rules (.has Γ e (bin implies (propTy k r C D) B)))
    (a : Derives rules (.coEq Γ γ r C D)) : Derives rules (.has Γ (capp e γ) B) :=
  CoreRules.apply ⟨.tmCApp _ _ _ Γ e γ B k r C D,⟨rfl⟩⟩
    (Fin.cases f (Fin.cases a (fun i => nomatch i)))

theorem castHas (f : Derives rules (.has Γ e A)) (a : Derives rules (.coEq Γ γ R A B)) :
    Derives rules (.has Γ (castTm e γ) B) :=
  CoreRules.apply ⟨.tmCast _ _ _ Γ e γ B A,⟨rfl⟩⟩ (Fin.cases f (Fin.cases a (fun i => nomatch i)))

theorem coSym {r} (h : Derives rules (.coEq Γ γ r A B)) : Derives rules (.coEq Γ (sym γ) r B A) :=
  CoreRules.apply ⟨.coSym _ _ _ Γ γ r B A,⟨rfl⟩⟩ (Fin.cases h (fun i => nomatch i))

theorem coTrans {r δ C} (l : Derives rules (.coEq Γ γ r A B)) (h : Derives rules (.coEq Γ δ r B C)) :
    Derives rules (.coEq Γ (trans γ δ) r A C) :=
  CoreRules.apply ⟨.coTrans _ _ _ Γ γ δ r A C B,⟨rfl⟩⟩ (Fin.cases l (Fin.cases h (fun i => nomatch i)))

theorem coNth {p h} {rs : Fin p → Role} {xs ys}
    (ok : rolesAt g h rs) (rigid : projectable h)
    (co : Derives rules (.coEq Γ γ R (tyApps h xs) (tyApps h ys))) (i : Fin p) :
    Derives rules (.coEq Γ (nth (i.val+1) γ) (rs i) (xs i) (ys i)) :=
  CoreRules.apply ⟨.coNth _ rs i _ _ _ Γ γ xs ys h ⟨ok,rigid⟩,⟨rfl⟩⟩
    (Fin.cases co (fun i => nomatch i))

theorem coBin {h C D r} (decl : info g h = some (.arr k (.arr l star),[r,r]))
    (rigid : projectable h)
    (co : Derives rules (.coEq Γ γ R (bin h A B) (bin h C D))) :
    Derives rules (.coEq Γ (nth 1 γ) r A C) ∧ Derives rules (.coEq Γ (nth 2 γ) r B D) := by
  have rs : rolesAt g h (fun _ : Fin 2 => r) := ⟨_,[],decl⟩
  let xs : Fin 2 → Ty E n := Fin.cases A (fun _ => B)
  let ys : Fin 2 → Ty E n := Fin.cases C (fun _ => D)
  exact ⟨coNth (xs := xs) (ys := ys) rs rigid co 0,coNth (xs := xs) (ys := ys) rs rigid co 1⟩

theorem coVar (ok : Derives rules (.valid Γ)) (i : Fin u) :
    Derives rules (.coEq Γ (cvar i) (Γ.cos i).r (Γ.cos i).lhs (Γ.cos i).rhs) :=
  CoreRules.apply ⟨.coVar _ _ _ Γ i,⟨rfl⟩⟩ (Fin.cases ok (fun i => nomatch i))

theorem coRefl {k} (a : Derives rules (.kind Γ A k)) : Derives rules (.coEq Γ (refl A) N A A) :=
  CoreRules.apply ⟨.coRefl _ _ _ Γ A k,⟨rfl⟩⟩ (Fin.cases a (fun i => nomatch i))

theorem coSub (h : Derives rules (.coEq Γ γ N A B)) : Derives rules (.coEq Γ (sub γ) R A B) :=
  CoreRules.apply ⟨.coSub _ _ _ Γ γ A B,⟨rfl⟩⟩ (Fin.cases h (fun i => nomatch i))

theorem coPhantom {k} (a : Derives rules (.kind Γ A k)) (b : Derives rules (.kind Γ B k)) :
    Derives rules (.coEq Γ (phantom A B) P A B) :=
  CoreRules.apply ⟨.coPhantom _ _ _ Γ A B k,⟨rfl⟩⟩ (Fin.cases a (Fin.cases b (fun i => nomatch i)))

theorem coAll {k a b γ} (h : Derives rules (.coEq (.ty Γ k) γ r a b))
    (l : Derives rules (.kind (.ty Γ k) a star)) (d : Derives rules (.kind (.ty Γ k) b star)) :
    Derives rules (.coEq Γ (allCo k γ) r (all k a) (all k b)) :=
  CoreRules.apply ⟨.coAll _ _ _ Γ k γ r a b,⟨rfl⟩⟩
    (Fin.cases h (Fin.cases l (Fin.cases d (fun i => nomatch i))))

theorem coApp {k x y δ} (f : Derives rules (.coEq Γ γ r A B)) (a : Derives rules (.coEq Γ δ N x y))
    (l : Derives rules (.kind Γ (tyapp A x) k)) (d : Derives rules (.kind Γ (tyapp B y) k)) :
    Derives rules (.coEq Γ (appCo γ δ) r (tyapp A x) (tyapp B y)) :=
  CoreRules.apply ⟨.coApp _ _ _ Γ γ δ r A x B y k,⟨rfl⟩⟩
    (Fin.cases f (Fin.cases a (Fin.cases l (Fin.cases d (fun i => nomatch i)))))

theorem coTyCon {k h} {rs : Fin b → Role} {xs ys gs}
    (roles : rolesAt g h rs) (l : Derives rules (.kind Γ (tyApps h xs) k))
    (d : Derives rules (.kind Γ (tyApps h ys) k))
    (args : ∀ i, Derives rules (.coEq Γ (gs i) (rs i) (xs i) (ys i))) :
    Derives rules (.coEq Γ (tyConCo b h gs) R (tyApps h xs) (tyApps h ys)) := by
  refine CoreRules.apply ⟨.coTyCon _ rs _ _ _ Γ h gs xs ys k roles,⟨rfl⟩⟩ ?_
  rintro (i | i)
  · exact Fin.cases l (Fin.cases d (fun i => nomatch i)) i
  · exact args i

theorem coFamily {k} {f : Symbol (.family b)} {xs ys gs}
    (l : Derives rules (.kind Γ (family f xs) k)) (d : Derives rules (.kind Γ (family f ys) k))
    (args : ∀ i, Derives rules (.coEq Γ (gs i) N (xs i) (ys i))) :
    Derives rules (.coEq Γ (familyCo f gs) N (family f xs) (family f ys)) := by
  refine CoreRules.apply ⟨.coFamily _ _ _ _ Γ f gs xs ys k,⟨rfl⟩⟩ ?_
  rintro (i | i)
  · exact Fin.cases l (Fin.cases d (fun i => nomatch i)) i
  · exact args i

end Languages.SystemFC.Base
