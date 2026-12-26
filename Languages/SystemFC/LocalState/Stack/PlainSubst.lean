import Languages.SystemFC.LocalState.Lifetime.Visibility

/-! Location matching and simultaneous substitution. Restrict substitution to the first k
variables referenced by the declaration. Under binders, weaken the restricted substitution
images uniformly. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {w v : World ops} {d e n p u m a b : Nat}

def LookupMap (w v : World ops) (d e : Nat) (σ : Fin n → Ty ops p) : Prop :=
  ∀ {k r i} {B : Ty ops k}, k ≤ d → (h : k ≤ n) → World.lookup w d r i = some B →
    World.lookup v e r i = some (substTy (fun j => σ (j.castLE h)) B)

theorem LookupMap.fixed {σ : Fin n → Ty ops p} (le : d ≤ p)
    (fix : ∀ i, (lt : i.val < d) → σ i = tvar ⟨i.val,Nat.lt_of_lt_of_le lt le⟩) :
    LookupMap w w d d σ := by
  intro k r i B l h t
  have eq : (fun j => σ (j.castLE h)) = fun j => tvar (Fin.castLE (Nat.le_trans l le) j) :=
    funext fun j => fix _ (Nat.lt_of_lt_of_le j.isLt l)
  rw [eq,← Base.renameAsSubst]
  exact lookup_rename t _ le (fun _ _ => rfl)

theorem LookupMap.apply {σ : Fin n → Ty ops p} (a : LookupMap w v d e σ)
    {r i} {A : Ty ops n} (m : World.lookup w d r i = some A) :
    World.lookup v e r i = some (substTy σ A) := by
  obtain ⟨k,ks,b,xs,h,eq,l,u,B,c,rfl⟩ := lookup_iff.mp m
  have small : World.lookup w d r i = some B :=
    lookup_iff.mpr ⟨k,ks,b,xs,h,eq,l,Nat.le_refl _,B,c,Base.renameId B⟩
  rw [Base.renameAsSubst,Base.substComp]
  exact a l u small

private def typesOf {s γ δ} (f : V.Sub S s γ δ) (h : V.sees s .ty) :
    Fin (γ .ty h) → Ty ops (δ .ty h) := fun i => inScope (f .ty h i)

private theorem liftTypes {s γ δ} (f : V.Sub S s γ δ) (q : V.Slot s)
    (h : V.sees q.child .ty) (i : Fin (γ .ty (q.subset _ h))) :
    typesOf ((V.sub S).lift q f) h (i.castAdd (q.bind .ty h)) =
      renameTy (Fin.castAdd (q.bind .ty h)) (typesOf f (q.subset _ h) i) := by
  simp only [typesOf,Visibility.sub,Visibility.scopes,Fin.addCases_left]
  apply typeChild
  intro j; rfl

private theorem liftLookup {s γ δ} {f : V.Sub S s γ δ} (q : V.Slot s)
    (h : V.sees q.child .ty) (l : d ≤ γ .ty (q.subset _ h)) (t : e ≤ δ .ty (q.subset _ h))
    (a : LookupMap w v d e (typesOf f (q.subset _ h))) :
    LookupMap w v d e (typesOf ((V.sub S).lift q f) h) := by
  intro k r i B kd kn m
  have old := a kd (Nat.le_trans kd l) m
  have new := lookup_rename old (Fin.castAdd (q.bind .ty h)) (Nat.le_add_right_of_le t)
    (fun _ _ => rfl)
  rw [Base.renameAsSubst,Base.substComp] at new
  refine new.trans (congrArg some (congrArg (fun σ => substTy σ B) ?_))
  funext j
  rw [← Base.renameAsSubst]
  exact (liftTypes f q h (j.castLE (Nat.le_trans kd l))).symm

private theorem typeImage {γ δ : V.Scope .ty} {x : (S).Term .ty γ}
    {h : γ = scope n 0 0} {t : δ = scope p 0 0} {f : V.Sub S .ty γ δ}
    {σ : Fin n → Ty ops p}
    (eq : ∀ i, HEq (f .ty trivial (Fin.cast (congrFun (congrFun h.symm .ty) trivial) i)) (σ i)) :
    inScope (V.subst S f x) t = substTy σ (inScope x h) := by
  subst γ δ
  change V.subst S f x = substTy σ x
  unfold substTy
  congr 1
  funext s hv i
  cases s <;> first | contradiction | exact eq_of_heq (eq _)

private theorem plainSub {i} (x : Tree (S).container i) (p : plain w d x)
    (iss : ∀ r, World.issued w r → World.issued v r)
    {δ} (f : V.Sub S i.1 i.2 δ) (img : ∀ t h i, plain v e (f t h i))
    (le : ∀ h : V.sees i.1 .ty, d ≤ i.2 .ty h ∧ e ≤ δ .ty h)
    (lookup : V.sees i.1 .tm → ∀ h, LookupMap w v d e (typesOf f h)) :
    plain v e (V.subst S f x) := by
  induction x with
  | @node i a cs ih =>
    rcases i with ⟨s,γ⟩
    rcases a with y|a
    · exact img _ _ _
    have ch (j) : plain v e (V.subst S ((V.sub S).lift (((S).children a).2 j) f) (cs j)) := by
      let q := ((S).children a).2 j
      apply ih j (plain_child p j)
      · intro t h i
        change Fin (γ t (q.subset _ h) + q.bind t h) at i
        cases i using Fin.addCases with
        | left i =>
          dsimp only [Visibility.sub]
          erw [Fin.addCases_left]
          apply plain_rename (img _ _ _)
          · intro hv
            have l := (le (q.subset _ (V.trans h hv))).2
            exact ⟨l,Nat.le_add_right_of_le l⟩
          · intros; rfl
        | right i =>
          dsimp only [Visibility.sub]
          erw [Fin.addCases_right]
          cases t <;> intro k <;> cases k
      · intro h
        obtain ⟨l,t⟩ := le (q.subset _ h)
        exact ⟨Nat.le_add_right_of_le l,Nat.le_add_right_of_le t⟩
      · intro tm h
        obtain ⟨l,t⟩ := le (q.subset _ h)
        exact liftLookup q h l t (lookup (q.subset _ tm) _)
    unfold Visibility.subst
    erw [Signature.Action.run_node]
    rcases a with a|a|a
    · cases a <;> exact ch
    · cases a <;> exact ch
    cases a <;> try exact ch
    case run => exact False.elim p
    case region t => exact iss t p
    case loc t j =>
      refine ⟨?_,ch ()⟩
      cases t with
      | live r => exact iss (.live r) p.1
      | retired r =>
        have m := LookupMap.apply (σ := typesOf f trivial) (lookup trivial trivial) (r := r) (i := j)
          (A := inScope (cs ()) (δ := scope (γ .ty trivial) 0 0)) p.1
        refine m.trans (congrArg some (typeImage ?_).symm)
        intro i
        dsimp only [Visibility.sub,Visibility.scopes,Signature.sum,Runtime.ops,Sum.elim,slot]
        erw [Fin.addCases_left]
        refine HEq.trans ?_ (show HEq (f .ty trivial i) (typesOf f trivial i) from ?_)
        · apply Base.weakId
          · funext t h; cases t <;> first | contradiction | rfl
          · intros; rfl
        · unfold typesOf
          exact (eqRec_heq ..).symm

theorem plainSubst {x : Tm ops n u m} {σ : Fin n → Ty ops p} {τ : Fin u → Co ops p a}
    {θ : Fin m → Tm ops p a b} (h : plain w d x) (iss : ∀ r, World.issued w r → World.issued v r)
    (le : d ≤ n) (te : e ≤ p) (look : LookupMap w v d e σ)
    (s : ∀ i, plain v e (σ i)) (t : ∀ i, plain v e (τ i)) (z : ∀ i, plain v e (θ i)) :
    plain v e (subst σ τ θ x) := by
  refine plainSub x h iss _ ?_ (fun _ => ⟨le,te⟩) ?_
  · intro j hv i
    cases j <;> first | contradiction | exact z i | exact plain_scope.mpr (s i)
                      | exact plain_scope.mpr (t i)
  · intro _ hv
    intro k r i B l t m
    refine (look l t m).trans (congrArg some (congrArg (fun s => substTy s B) ?_))
    funext j
    exact Base.scopeRoundTrip.symm

theorem plainSubstTy {A : Ty ops n} {σ : Fin n → Ty ops p}
    (h : plain w n A) (iss : ∀ r, World.issued w r → World.issued v r)
    (s : ∀ i, plain v p (σ i)) : plain v p (substTy σ A) := by
  refine plainSub A h iss _ ?_ (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩) (fun no => False.elim no)
  intro j hv i; cases j <;> first | contradiction | exact s i

end Languages.SystemFC.WithST
