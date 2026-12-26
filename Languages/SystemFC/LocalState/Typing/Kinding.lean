import Languages.SystemFC.LocalState.Typing.Static
import Languages.SystemFC.Safety.Typing.Kinding

/-! Type substitution needs only preservation of live region names. Since it ignores the cell type
sequence, judgments also transfer to an empty store for the same region. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (kindVar validTy up)
variable {g : WithPrelude source} {n u m p v w r l : Nat} {Γ : Env ops n u m}
  {Δ : Env ops p v w} {A : Ty ops n} {k : Kind} {ts : Fin l → Ty ops n}

theorem validOfKind (h : Holds g (.kind Γ A k)) : Holds g (.valid Γ) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.ValidKind (rules g)) from cases.derive h
  refine staticCases Base.ValidKindCases ?_
  rintro j ⟨rule,s⟩ ps _
  cases rule <;> rcases s with ⟨rfl⟩ <;> first | exact True.intro | exact ps (0 : Fin 1)

theorem validOfHas {e} (h : Holds g (.has Γ e A)) : Holds g (.valid Γ) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.ValidHas (rules g)) from cases.derive h
  refine staticCases (Base.ValidHasCases validOfKind) ?_
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  case primTy => exact ps (0 : Fin 1)
  case locTy | retiredLocTy => exact validOfKind (ps (0 : Fin 1))
  case runTy => exact validOfKind (ps (1 : Fin 2))
  case getTy => exact ih (0 : Fin 1)
  case setTy | seqTy => exact ih (0 : Fin 2)

theorem kindUnique {j} (h : Holds g (.kind Γ A k)) (h' : Holds g (.kind Γ A j)) : k = j := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.UniqueKind (rules g)) from cases.derive h j h'
  refine staticCases Base.UniqueKindCases ?_
  rintro i ⟨rule,s⟩ _ _
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    intro _ h
    obtain ⟨⟨a,b⟩,_⟩ := extension h True.intro
    cases a <;> rcases b with ⟨e⟩ <;> cases e <;> rfl

theorem validStoreInv (h : Holds g (.valid (extendStore Γ r ts))) :
    unused Γ r ∧ Holds g (.valid Γ) ∧
      ∀ i, Holds g (.kind (extendStore Γ r (size := 0) Fin.elim0) (ts i) star) := by
  replace h := extension h True.intro
  unfold extendStore at h
  generalize eq : storeSig r l ts = d at h
  obtain ⟨⟨a,b⟩,ps⟩ := h
  cases a <;> rcases b with ⟨e⟩ <;> cases e
  cases (Tree.node.inj eq).1
  cases funext (fun i => Base.unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) i))
  exact ⟨by assumption,ps (.inl (0 : Fin 1)),fun i => ps (.inr i)⟩

theorem localStore (d : LocalDecl ops n) : ∃ r l ts, d = storeSig r l ts := by
  obtain ⟨v|a|a|a,f⟩ := d
  · nomatch v.1.down
  · cases a
  · cases a with
    | storeSig r l =>
      refine ⟨r,l,fun i => inScope (f i),?_⟩
      congr 1
      exact funext fun _ => Base.scopeRoundTrip.symm
  · cases a

theorem storeInj {r' l'} {us : Fin l' → Ty ops n}
    (e : storeSig r l ts = storeSig r' l' us) : r = r' ∧ (⟨l,ts⟩ : Σ b, Fin b → Ty ops n) = ⟨l',us⟩ := by
  cases (Tree.node.inj e).1
  cases funext (fun i => Base.unScope (congrFun (eq_of_heq (Tree.node.inj e).2) i))
  exact ⟨rfl,rfl⟩

private theorem renChild {γ δ : V.Scope .ty} {a : scope n 0 0 = γ} {b : scope p 0 0 = δ}
    {f : V.Ren .ty γ δ} {ρ : Fin n → Fin p}
    (eq : ∀ i, (f .ty trivial (Fin.cast (congrFun (congrFun a .ty) trivial) i)).val = (ρ i).val) :
    (V.ren (SystemFC.ops ⊕ₛ ops)).run f (inScope A a) = inScope (renameTy ρ A) b := by
  cases a; cases b
  change V.rename _ f A = _
  unfold renameTy
  congr 1
  funext v h i
  cases v <;> first | contradiction | exact Fin.ext (eq i)

theorem renameStore (f : V.Ren .localDecl (scope n 0 0) (scope p 0 0)) :
    V.rename (SystemFC.ops ⊕ₛ ops) f (storeSig r l ts) =
      storeSig r l (fun i => renameTy (f .ty trivial) (ts i)) := by
  unfold storeSig Visibility.rename
  erw [Signature.Action.run_node]
  congr 1
  funext i
  apply renChild
  intro j
  dsimp only [Visibility.ren, Visibility.scopes, Signature.sum, ST.ops, source, Sum.elim, slot]
  erw [Fin.addCases_left]
  rfl

theorem storeTy {k} {ts : Fin l → Ty ops (n+1)} :
    storeSig r l ts ∈ (Γ.ty k).localDecls ↔
      ∃ us, storeSig r l us ∈ Γ.localDecls ∧ ts = fun i => renameTy Fin.castSucc (us i) := by
  rw [Env.localDecls,List.mem_map]
  constructor
  · rintro ⟨d,mem,e⟩
    obtain ⟨s,b,us,rfl⟩ := localStore d
    rw [renameStore] at e
    obtain ⟨rfl,eq⟩ := storeInj e
    cases eq
    exact ⟨us,mem,rfl⟩
  · rintro ⟨us,mem,rfl⟩
    refine ⟨_,mem,?_⟩
    exact renameStore _

theorem unusedTy : unused (Γ.ty k) r ↔ unused Γ r := by
  constructor
  · intro h l us mem
    exact h l _ (storeTy.mpr ⟨us,mem,rfl⟩)
  · intro h l us mem
    obtain ⟨_,m,_⟩ := storeTy.mp mem
    exact h _ _ m

theorem storeUnique {l'} {us : Fin l' → Ty ops n} (ok : Holds g (.valid Γ))
    (a : storeSig r l ts ∈ Γ.localDecls) (b : storeSig r l' us ∈ Γ.localDecls) :
    (⟨l,ts⟩ : Σ d, Fin d → Ty ops n) = ⟨l',us⟩ := by
  induction Γ with
  | empty => cases a
  | ty Γ k ih =>
    obtain ⟨_,a',rfl⟩ := storeTy.mp a
    obtain ⟨_,b',rfl⟩ := storeTy.mp b
    cases ih (Base.validTyInv ok) a' b'
    rfl
  | tm _ _ ih => exact ih (validOfKind (Base.validTmInv ok)) a b
  | co _ _ ih => exact ih (validOfKind (Base.validCoInv ok)) a b
  | localDecl Γ d ih =>
    obtain ⟨s,c,vs,rfl⟩ := localStore d
    obtain ⟨fresh,ok,_⟩ := validStoreInv (Γ := Γ) (ts := vs) (r := s) ok
    rw [Env.localDecls,List.mem_cons] at a b
    rcases a with a|a <;> rcases b with b|b
    · exact (storeInj (a.trans b.symm)).2
    · cases (storeInj a).1; exact False.elim (fresh _ _ b)
    · cases (storeInj b).1; exact False.elim (fresh _ _ a)
    · exact ih ok a b

theorem liveKind (ok : Holds g (.valid Γ)) (mem : ¬ unused Γ r) :
    Holds g (.kind Γ (region (.live r)) star) := by
  unfold unused at mem
  obtain ⟨l,mem⟩ := Classical.not_forall.mp mem
  obtain ⟨ts,mem⟩ := Classical.not_forall.mp mem
  exact .apply (.inr (.inl ⟨.regionTy l _ _ _ Γ r ts (Classical.byContradiction mem),⟨rfl⟩⟩))
    (Fin.cases ok (fun i => nomatch i))

def Includes (Γ : Env ops n u m) (Δ : Env ops p v w) := ∀ r, unused Δ r → unused Γ r

theorem Includes.ty (inc : Includes Γ Δ) (k : Kind) : Includes (Γ.ty k) (Δ.ty k) :=
  fun r h => unusedTy.mpr (inc r (unusedTy.mp h))

theorem substRegion (σ : Fin n → Ty ops p) (r : Region) :
    substTy σ (region r) = region r := by
  unfold substTy region Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i; cases i

private theorem kindMap
    (maps : ∀ {n u m p v w}, Env ops n u m → Env ops p v w → (Fin n → Ty ops p) → Prop)
    (atVar : ∀ {n u m p v w} {Γ : Env ops n u m} {Δ : Env ops p v w}
      {σ}, maps Γ Δ σ → Holds g (.valid Δ) → ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (extend : ∀ {n u m p v w} {Γ : Env ops n u m} {Δ : Env ops p v w}
      {σ}, maps Γ Δ σ → Holds g (.valid Δ) → ∀ l, maps (.ty Γ l) (.ty Δ l) (up σ))
    (h : Holds g (.kind Γ A k)) {σ} (ok : Holds g (.valid Δ)) (inc : Includes Γ Δ)
    (f : maps Γ Δ σ) : Holds g (.kind Δ (substTy σ A) k) := by
  suffices cases : IC.Cases (rules g) (rules g)
      (Base.KindMap (fun Γ Δ σ => Includes Γ Δ ∧ maps Γ Δ σ) (rules g)) from
    cases.derive h ok ⟨inc,f⟩
  refine staticCases (Base.kindMapCases _ (fun p => atVar p.2)
    (fun p ok k => ⟨p.1.ty k,extend p.2 ok k⟩)) ?_
  rintro i ⟨rule,s⟩ _ _
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals
    intro p v w Δ σ ok map
    rw [substRegion]
  case regionTy =>
    rename_i ts mem _ _
    exact liveKind ok (fun bad => map.1 _ bad _ ts mem)
  case retiredTy =>
    exact .apply (.inr (.inl ⟨.retiredTy _ _ _ _ Δ,⟨rfl⟩⟩)) (Fin.cases ok (fun i => nomatch i))

theorem kindRename (h : Holds g (.kind Γ A k)) (ok : Holds g (.valid Δ))
    (inc : Includes Γ Δ) (ρ : Fin n → Fin p) (f : ∀ i, Δ.types (ρ i) = Γ.types i) :
    Holds g (.kind Δ (renameTy ρ A) k) := by
  rw [Base.renameAsSubst]
  refine kindMap (fun Γ Δ σ => ∀ i, ∃ j, σ i = tvar j ∧ Δ.types j = Γ.types i)
    ?_ ?_ h ok inc (fun i => ⟨ρ i,rfl,f i⟩)
  · intro _ _ _ _ _ _ Γ Δ σ map ok i
    obtain ⟨j,eq,ty⟩ := map i
    rw [eq,← ty]; exact kindVar ok j
  · intro _ _ _ p _ _ Γ Δ σ map _ l i
    cases i using Fin.lastCases with
    | last => exact ⟨Fin.last p,by rw [up,snoc_last],by simp only [Env.types,snoc_last]⟩
    | cast i =>
      obtain ⟨j,eq,ty⟩ := map i
      exact ⟨j.castSucc,by rw [up,snoc_castSucc,eq]; rfl,by simp only [Env.types,snoc_castSucc,ty]⟩

theorem kindSubst (h : Holds g (.kind Γ A k)) (ok : Holds g (.valid Δ)) (inc : Includes Γ Δ)
    {σ : Fin n → Ty ops p} (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i))) :
    Holds g (.kind Δ (substTy σ A) k) := by
  refine kindMap (fun Γ Δ σ => ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (fun map _ => map) ?_ h ok inc f
  intro _ _ _ p _ _ Γ Δ σ map ok l i
  cases i using Fin.lastCases with
  | last =>
    have v := kindVar (validTy ok l) (Fin.last p)
    simp only [up,Env.types,snoc_last] at v ⊢
    exact v
  | cast i =>
    simp only [up,Env.types,snoc_castSucc]
    exact kindRename (map i) (validTy ok l) (fun _ => unusedTy.mp)
      Fin.castSucc (fun j => snoc_castSucc _ _ j)

theorem includesOfSupports (inc : Base.Supports Γ Δ) : Includes Γ Δ := by
  intro r fresh l ts mem
  exact inc (fun Ξ => ¬ unused Ξ r) (fun _ _ => not_congr unusedTy) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ _ old h => old (fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)))
    (fun h => h l ts mem) fresh

instance : Base.KindRules (rules g) where
  valid := validOfKind
  unique := kindUnique
  drop := by
    intro _ _ _ Γ d ok
    obtain ⟨r,l,ts,rfl⟩ := localStore d
    exact (validStoreInv (Γ := Γ) (r := r) (ts := ts) ok).2.1
  subst := fun a ok inc => kindSubst a ok (includesOfSupports inc)

end Languages.SystemFC.WithST
