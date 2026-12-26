import Languages.SystemFC.Safety.Typing.Types

/-! FC kinding rules consult only type variable declarations and context well-formedness. Under
universal types add a variable of the same kind to both substitution source and target. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Judgment Kind Role

section
variable {E : Syntax} [Decl E E] {δ : IC (Judgment E)} {g : Parameter E} [CoreRules δ g]
  {n u m p : Nat} {Γ : Env E n u m} {A B : Ty E n} {k l : Kind}

include g

theorem validEmpty : Derives δ (.valid .empty) :=
  CoreRules.intro ⟨⟨.ctxEmpty,⟨rfl⟩⟩,(fun i => nomatch i)⟩

theorem validTy (ok : Derives δ (.valid Γ)) (k : Kind) : Derives δ (.valid (.ty Γ k)) :=
  CoreRules.intro ⟨⟨.ctxT _ _ _ Γ k,⟨rfl⟩⟩,(Fin.cases ok (fun i => nomatch i))⟩

theorem validTm (h : Derives δ (.kind Γ A star)) : Derives δ (.valid (.tm Γ A)) :=
  CoreRules.intro ⟨⟨.ctxM _ _ _ Γ A,⟨rfl⟩⟩,(Fin.cases h (fun i => nomatch i))⟩

theorem validCo {q : Eqn E n} (h : Derives δ (.kind Γ q.ty star)) :
    Derives δ (.valid (.co Γ q)) :=
  CoreRules.intro ⟨⟨.ctxC _ _ _ Γ q.k q.r q.lhs q.rhs,⟨rfl⟩⟩,(Fin.cases h (fun i => nomatch i))⟩

local macro "invertValid " h:ident " with " ps:ident : tactic => `(tactic| (
  obtain ⟨⟨r,s⟩,$ps:ident⟩ := $h
  cases r <;> rcases s with ⟨e⟩ <;> cases e))

theorem validTyInv (h : Derives δ (.valid (.ty Γ k))) : Derives δ (.valid Γ) := by
  replace h := CoreRules.invert h (fun bad => bad)
  invertValid h with ps
  exact ps (0 : Fin 1)

theorem validTmInv (h : Derives δ (.valid (.tm Γ A))) : Derives δ (.kind Γ A star) := by
  replace h := CoreRules.invert h (fun bad => bad)
  invertValid h with ps
  exact ps (0 : Fin 1)

theorem validCoInv {q : Eqn E n} (h : Derives δ (.valid (.co Γ q))) :
    Derives δ (.kind Γ q.ty star) := by
  replace h := CoreRules.invert h (fun bad => bad)
  invertValid h with ps
  exact ps (0 : Fin 1)

def ValidKind (δ : IC (Judgment E)) : Judgment E → Prop
    | .kind Γ _ _ => Derives δ (.valid Γ)
    | _ => True

theorem ValidKindCases : IC.Cases δ (IC.collect (typing (env := g))) (ValidKind δ) := by
  rintro j ⟨r,s⟩ ps ih
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  case tyVar | tyConst => exact ps (0 : Fin 1)
  case tyApp => exact ih (0 : Fin 2)
  case tyForall => exact validTyInv (ih (0 : Fin 1))
  case tyFam => exact ps (.inl (0 : Fin 1))

def ValidHas (δ : IC (Judgment E)) : Judgment E → Prop
    | .has Γ _ _ => Derives δ (.valid Γ)
    | _ => True

theorem ValidHasCases (validOfKind : ∀ {n u m} {Γ : Env E n u m} {A k},
    Derives δ (.kind Γ A k) → Derives δ (.valid Γ)) : IC.Cases δ (IC.collect (typing (env := g))) (ValidHas δ) := by
  rintro j ⟨r,s⟩ ps ih
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  case tmVar | tmData => exact ps (0 : Fin 1)
  case tmApp | tmTApp | tmCApp | tmCast => exact ih (0 : Fin 2)
  case tmAbs => exact validOfKind (validTmInv (ih (0 : Fin 1)))
  case tmTAbs => exact validTyInv (ih (0 : Fin 1))
  case tmCAbs => exact validOfKind (validCoInv (ih (0 : Fin 1)))
  case tmCase => exact ih (.inl (0 : Fin 2))
  case tmContra => exact validOfKind (ps (1 : Fin 2))

theorem kindVar (ok : Derives δ (.valid Γ)) (i : Fin n) : Derives δ (.kind Γ (tvar i) (Γ.types i)) :=
  CoreRules.intro ⟨⟨.tyVar _ _ _ Γ i,⟨rfl⟩⟩,(Fin.cases ok (fun i => nomatch i))⟩

theorem kindConst {h rs} (ok : Derives δ (.valid Γ)) (d : info g h = some (k,rs)) :
    Derives δ (.kind Γ (constant h) k) :=
  CoreRules.intro ⟨⟨.tyConst _ _ _ Γ h k rs d,⟨rfl⟩⟩,(Fin.cases ok (fun i => nomatch i))⟩

theorem kindApp (f : Derives δ (.kind Γ A (.arr l k))) (x : Derives δ (.kind Γ B l)) :
    Derives δ (.kind Γ (tyapp A B) k) :=
  CoreRules.intro ⟨⟨.tyApp _ _ _ Γ A B k l,⟨rfl⟩⟩,(Fin.cases f (Fin.cases x (fun i => nomatch i)))⟩

theorem kindAll {a} (h : Derives δ (.kind (.ty Γ k) a star)) : Derives δ (.kind Γ (all k a) star) :=
  CoreRules.intro ⟨⟨.tyForall _ _ _ Γ k a,⟨rfl⟩⟩,(Fin.cases h (fun i => nomatch i))⟩

theorem kindFam {f : Symbol (.family p)} {ks xs} (d : g.families f = some (ks,k))
    (ok : Derives δ (.valid Γ)) (args : ∀ i, Derives δ (.kind Γ (xs i) (ks i))) :
    Derives δ (.kind Γ (family f xs) k) := by
  refine CoreRules.intro ⟨⟨.tyFam p ks _ _ _ Γ f xs k d,⟨rfl⟩⟩,?_⟩
  rintro (i | i)
  · exact Fin.cases ok (fun j => nomatch j) i
  · exact args i

local macro "invertKind " a:term " at " h:ident " with " eq:ident ppSpace ps:ident : tactic =>
  `(tactic| (
    replace $h := CoreRules.invert $h (fun bad => bad)
    generalize $eq : $a = term at *
    invertValid $h with $ps
    all_goals try cases ($eq)))

theorem kindAppInv (h : Derives δ (.kind Γ (tyapp A B) k)) :
    ∃ l, Derives δ (.kind Γ A (.arr l k)) ∧ Derives δ (.kind Γ B l) := by
  invertKind (tyapp A B) at h with eq ps
  obtain ⟨rfl,rfl⟩ := appInj eq
  exact ⟨_,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem kindConstInv {j} (h : Derives δ (.kind Γ (constant j) k)) :
    ∃ rs, info g j = some (k,rs) := by
  invertKind (constant j) at h with eq ps
  cases constInj eq
  exact ⟨_,by assumption⟩

theorem kindAllInv {a} (h : Derives δ (.kind Γ (all k a) l)) :
    l = star ∧ Derives δ (.kind (.ty Γ k) a star) := by
  invertKind (all k a) at h with eq ps
  obtain ⟨rfl,rfl⟩ := allInj eq
  exact ⟨rfl,ps (0 : Fin 1)⟩

def UniqueKind (δ : IC (Judgment E)) : Judgment E → Prop
    | .kind Γ a k => ∀ l, Derives δ (.kind Γ a l) → k = l
    | _ => True

theorem UniqueKindCases : IC.Cases δ (IC.collect (typing (env := g))) (UniqueKind δ) := by
  rintro j ⟨r,s⟩ ps ih
  clear ps
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  all_goals intro l h
  case tyApp =>
    obtain ⟨_,f,_⟩ := kindAppInv h
    exact (Kind.arr.inj (ih (0 : Fin 2) _ f)).2
  case tyConst =>
    rename_i decl
    obtain ⟨_,d⟩ := kindConstInv h
    exact (Prod.mk.inj (Option.some.inj (decl.symm.trans d))).1
  case tyForall => exact (kindAllInv h).1.symm
  case tyVar =>
    rename_i i
    replace h := CoreRules.invert h (fun bad => bad)
    generalize eq : (tvar (E := E) i) = t at h
    invertValid h with ps
    all_goals cases eq
    rfl
  case tyFam =>
    rename_i f xs k decl
    replace h := CoreRules.invert h (fun bad => bad)
    generalize eq : family f xs = t at h
    invertValid h with ps
    all_goals try cases eq
    cases (Tree.node.inj eq).1
    rename_i decl'
    exact (Prod.mk.inj (Option.some.inj (decl.symm.trans decl'))).2

variable (maps : ∀ {n u m p v w}, Env E n u m → Env E p v w → (Fin n → Ty E p) → Prop)

def KindMap (δ : IC (Judgment E)) : Judgment E → Prop
    | .kind Γ A k => ∀ {p v w} {Δ : Env E p v w} {σ},
      Derives δ (.valid Δ) → maps Γ Δ σ → Derives δ (.kind Δ (substTy σ A) k)
    | _ => True

theorem kindMapCases
    (atVar : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w}
      {σ}, maps Γ Δ σ → Derives δ (.valid Δ) → ∀ i, Derives δ (.kind Δ (σ i) (Γ.types i)))
    (extend : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w}
      {σ}, maps Γ Δ σ → Derives δ (.valid Δ) → ∀ l, maps (.ty Γ l) (.ty Δ l) (up σ)) :
    IC.Cases δ (IC.collect (typing (env := g))) (KindMap maps δ) := by
  rintro j ⟨r,s⟩ ps ih
  clear ps
  cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try exact True.intro
  all_goals intro p v w Δ σ ok f
  case tyVar => exact atVar f ok _
  case tyApp => rw [substApp]; exact kindApp (ih (0 : Fin 2) ok f) (ih (1 : Fin 2) ok f)
  case tyConst => rw [substConstant]; exact kindConst ok (by assumption)
  case tyForall =>
    rw [substAll]; exact kindAll (ih (0 : Fin 1) (validTy ok _) (extend f ok _))
  case tyFam =>
    rename_i decl
    rw [substFamily]; exact kindFam decl ok (fun i => ih (.inr i) ok f)

end

variable {g : Parameter baseSyntax} {n u m p v w : Nat} {Γ : Env baseSyntax n u m}
  {Δ : Env baseSyntax p v w} {A B : Ty baseSyntax n} {k l : Kind}

theorem validOfKind (h : Holds g (.kind Γ A k)) : Holds g (.valid Γ) :=
  (IC.Cases.sum (ValidKindCases (δ := (Base g).staticRules)) .empty).derive h

theorem validOfHas {e} (h : Holds g (.has Γ e A)) : Holds g (.valid Γ) :=
  (IC.Cases.sum (ValidHasCases (δ := (Base g).staticRules) validOfKind) .empty).derive h

theorem kindUnique (h : Holds g (.kind Γ A k)) (h' : Holds g (.kind Γ A l)) : k = l :=
  (IC.Cases.sum (UniqueKindCases (δ := (Base g).staticRules)) .empty).derive h l h'

private theorem kindMap
    (maps : ∀ {n u m p v w}, Env baseSyntax n u m → Env baseSyntax p v w →
      (Fin n → Ty baseSyntax p) → Prop)
    (atVar : ∀ {n u m p v w} {Γ : Env baseSyntax n u m} {Δ : Env baseSyntax p v w}
      {σ}, maps Γ Δ σ → Holds g (.valid Δ) → ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (extend : ∀ {n u m p v w} {Γ : Env baseSyntax n u m} {Δ : Env baseSyntax p v w}
      {σ}, maps Γ Δ σ → Holds g (.valid Δ) → ∀ l, maps (.ty Γ l) (.ty Δ l) (up σ))
    (h : Holds g (.kind Γ A k)) {σ} (ok : Holds g (.valid Δ)) (f : maps Γ Δ σ) :
    Holds g (.kind Δ (substTy σ A) k) :=
  (IC.Cases.sum (kindMapCases (δ := (Base g).staticRules) maps atVar extend) .empty).derive h ok f

theorem kindRename (h : Holds g (.kind Γ A k)) (ok : Holds g (.valid Δ))
    (ρ : Fin n → Fin p) (f : ∀ i, Δ.types (ρ i) = Γ.types i) :
    Holds g (.kind Δ (renameTy ρ A) k) := by
  rw [renameAsSubst]
  refine kindMap (fun Γ Δ σ => ∀ i, ∃ j, σ i = tvar j ∧ Δ.types j = Γ.types i)
    ?_ ?_ h ok (fun i => ⟨ρ i,rfl,f i⟩)
  · intro _ _ _ _ _ _ Γ Δ σ map ok i
    obtain ⟨j,eq,ty⟩ := map i
    rw [eq,← ty]; exact kindVar ok j
  · intro _ _ _ p _ _ Γ Δ σ map _ l i
    cases i using Fin.lastCases with
    | last => exact ⟨Fin.last p,by rw [up,snoc_last],by simp only [Env.types,snoc_last]⟩
    | cast i =>
      obtain ⟨j,eq,ty⟩ := map i
      exact ⟨j.castSucc,by rw [up,snoc_castSucc,eq]; rfl,by simp only [Env.types,snoc_castSucc,ty]⟩

theorem kindSubst (h : Holds g (.kind Γ A k)) (ok : Holds g (.valid Δ))
    {σ : Fin n → Ty baseSyntax p} (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i))) :
    Holds g (.kind Δ (substTy σ A) k) := by
  refine kindMap (fun Γ Δ σ => ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (fun map _ => map) ?_ h ok f
  intro _ _ _ p _ _ Γ Δ σ map ok l i
  cases i using Fin.lastCases with
  | last =>
    have v := kindVar (validTy ok l) (Fin.last p)
    simp only [up,Env.types,snoc_last] at v ⊢
    exact v
  | cast i =>
    simp only [up,Env.types,snoc_castSucc]
    exact kindRename (map i) (validTy ok l) Fin.castSucc (fun j => snoc_castSucc _ _ j)

theorem kindInst {T} (h : Holds g (.kind (.ty Γ l) T k)) (a : Holds g (.kind Γ A l)) :
    Holds g (.kind Γ (substTy (snoc tvar A) T) k) := by
  apply kindSubst h (validOfKind a)
  intro i
  cases i using Fin.lastCases with
  | last => simp only [Env.types,snoc_last]; exact a
  | cast i => simp only [Env.types,snoc_castSucc]; exact kindVar (validOfKind a) i

theorem typeContextSucc {E : Syntax} (ks : Fin (n+1) → Kind) :
    typeContext (E := E) ks =
      .ty (typeContext (fun i : Fin n => ks i.castSucc)) (ks (Fin.last n)) := by
  unfold typeContext
  rw [extendMany]
  generalize (extendMany (F := fun i => Env E i 0 0) Env.ty .empty
    (fun i : Fin n => ks i.castSucc)) = Γ
  exact (show ∀ {i j} (e : i = j) (Γ : Env E i 0 0) (k : Kind),
    (e ▸ Γ : Env E j 0 0).ty k = (congrArg (· + 1) e ▸ Γ.ty k) from
      by intros; subst_vars; rfl) (Nat.zero_add n) Γ (ks (Fin.last n)) |>.symm

theorem typeContextTypes {E : Syntax} (ks : Fin n → Kind) : (typeContext (E := E) ks).types = ks := by
  induction n with
  | zero => exact funext fun i => nomatch i
  | succ n ih =>
    rw [typeContextSucc,Env.types,ih]
    funext i
    cases i using Fin.lastCases <;> simp only [snoc_last,snoc_castSucc]

section
variable {E : Syntax}

/-- Transport any property invariant under ordinary binding and preserved by adding local
declarations. For ST instantiate it with “region r is declared”. -/
def Supports (Γ : Env E n u m) (Δ : Env E p v w) :=
  ∀ (P : ∀ {i j k}, Env E i j k → Prop),
    (∀ {i j k} (Ξ : Env E i j k) l, P (.ty Ξ l) ↔ P Ξ) →
    (∀ {i j k} (Ξ : Env E i j k) q, P (.co Ξ q) ↔ P Ξ) →
    (∀ {i j k} (Ξ : Env E i j k) a, P (.tm Ξ a) ↔ P Ξ) →
    (∀ {i j k} (Ξ : Env E i j k) d, P Ξ → P (.localDecl Ξ d)) → P Γ → P Δ

theorem supportsEmpty (Δ : Env E p v w) : Supports .empty Δ := by
  intro P t c x l h
  induction Δ with
  | empty => exact h
  | ty _ _ ih => exact (t ..).mpr ih
  | co _ _ ih => exact (c ..).mpr ih
  | tm _ _ ih => exact (x ..).mpr ih
  | localDecl _ _ ih => exact l _ _ ih

theorem supportsTypes (ks : Fin n → Kind) (Δ : Env E p v w) : Supports (typeContext ks) Δ := by
  induction n with
  | zero => exact supportsEmpty _
  | succ n ih =>
    rw [typeContextSucc]
    exact fun P t c x l h => ih _ P t c x l ((t ..).mp h)

/-- Properties of kinding judgments required of each extension by FC regularity. -/
class KindRules (D : IC (Judgment E)) : Prop where
  valid : ∀ {n u m} {Γ : Env E n u m} {A k}, Derives D (.kind Γ A k) → Derives D (.valid Γ)
  unique : ∀ {n u m} {Γ : Env E n u m} {A k l},
    Derives D (.kind Γ A k) → Derives D (.kind Γ A l) → k = l
  drop : ∀ {n u m} {Γ : Env E n u m} {d}, Derives D (.valid (.localDecl Γ d)) → Derives D (.valid Γ)
  subst : ∀ {n u m p v w} {Γ : Env E n u m} {Δ : Env E p v w} {A k} {σ : Fin n → Ty E p},
    Derives D (.kind Γ A k) → Derives D (.valid Δ) → Supports Γ Δ →
    (∀ i, Derives D (.kind Δ (σ i) (Γ.types i))) → Derives D (.kind Δ (substTy σ A) k)

instance : KindRules (Base g).staticRules where
  valid := validOfKind
  unique := kindUnique
  drop := by
    rintro _ _ _ _ ⟨v|a|z,_⟩
    · nomatch v.1.down
    · cases a
    · nomatch z
  subst := fun a ok _ => kindSubst a ok

variable [Decl E E] {D : IC (Judgment E)} {G : Parameter E} [CoreRules D G] [KindRules D]
  {Γ : Env E n u m} {Δ : Env E p v w} {A : Ty E n}
include G

theorem KindRules.rename (h : Derives D (.kind Γ A k)) (ok : Derives D (.valid Δ))
    (inc : Supports Γ Δ) (ρ : Fin n → Fin p) (f : ∀ i, Δ.types (ρ i) = Γ.types i) :
    Derives D (.kind Δ (renameTy ρ A) k) := by
  rw [renameAsSubst]
  apply KindRules.subst h ok inc
  intro i; rw [← f]; exact kindVar ok _

theorem KindRules.inst {T} (h : Derives D (.kind (.ty Γ l) T k)) (a : Derives D (.kind Γ A l)) :
    Derives D (.kind Γ (substTy (snoc tvar A) T) k) := by
  apply KindRules.subst h (KindRules.valid a) (fun _ t _ _ _ => (t ..).mp)
  intro i
  cases i using Fin.lastCases with
  | last => simp only [Env.types,snoc_last]; exact a
  | cast i => simp only [Env.types,snoc_castSucc]; exact kindVar (KindRules.valid a) i

end
end Languages.SystemFC.Base
