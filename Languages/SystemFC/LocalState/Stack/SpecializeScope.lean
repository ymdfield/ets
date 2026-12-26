import Languages.SystemFC.LocalState.Stack.Specialize

/-! Sequence of type abstractions open at type application. The contexts of `Inserted` differ only
at variable n. Match the corresponding kind in the visible part of the declaration against the
type argument. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
variable {g : WithPrelude source} {n k j : Nat} {Γ : Env ops n 0 0}
  {Δ : Env ops (k+1) 0 0} {Θ : Env ops k 0 0} {w : World ops} {A : Ty ops n} {K : Kind}

inductive Inserted (Γ : Env ops n 0 0) (K : Kind) :
    ∀ {k}, Env ops (k+1) 0 0 → Env ops k 0 0 → Prop where
  | here : Inserted Γ K (Γ.ty K) Γ
  | under {k : Nat} {Δ : Env ops (k+1) 0 0} {Θ : Env ops k 0 0} (L : Kind) :
      Inserted Γ K Δ Θ → Inserted Γ K (Δ.ty L) (Θ.ty L)

theorem Inserted.le (a : Inserted Γ K Δ Θ) : n ≤ k := by
  induction a with
  | here => exact Nat.le_refl _
  | under _ _ ih => exact Nat.le_succ_of_le ih

private theorem Inserted.kinds (a : Inserted Γ K Δ Θ) :
    (∀ i : Fin n, Δ.types ⟨i.val,by have := a.le; omega⟩ = Γ.types i) ∧
    Δ.types ⟨n,Nat.lt_succ_of_le a.le⟩ = K ∧ Θ.types = Δ.types ∘ skipTy n := by
  induction a with
  | here =>
    refine ⟨snoc_castSucc _ _,snoc_last _ _,?_⟩
    funext i; simp [skipTy,i.isLt,Env.types,snoc_castSucc]
  | @under k Δ Θ L a ih =>
    have le := a.le
    refine ⟨?_,?_,?_⟩
    · intro i
      exact (snoc_castSucc Δ.types L ⟨i.val,by omega⟩).trans (ih.1 i)
    · exact (snoc_castSucc Δ.types L ⟨n,by omega⟩).trans ih.2.1
    · funext i
      cases i using Fin.lastCases with
      | last =>
        simp only [Function.comp_apply,Env.types,snoc_last,skipTy,Fin.val_last,
          Nat.not_lt_of_ge le,↓reduceIte]
        exact (snoc_last Δ.types L).symm
      | cast i =>
        have h : skipTy n i.castSucc = (skipTy n i).castSucc := by
          unfold skipTy; simp only [Fin.val_castSucc]; split <;> rfl
        simp only [Function.comp_apply,Env.types,snoc_castSucc,h,ih.2.2]

private theorem Inserted.stores (a : Inserted Γ K Δ Θ) :
    Includes Γ Δ ∧ Includes Δ Θ ∧ Stores Θ Δ (tvar ∘ skipTy n) := by
  induction a with
  | here =>
    refine ⟨fun _ => unusedTy.mp,fun _ => unusedTy.mpr,?_⟩
    intro r l ts m
    refine ⟨l,_,storeTy.mpr ⟨ts,m,rfl⟩,Nat.le_refl _,?_⟩
    intro i
    have eq : @skipTy n n = Fin.castSucc := funext fun i => by simp [skipTy,i.isLt]
    rw [eq]; exact Base.renameAsSubst _ _
  | @under k Δ Θ L a ih =>
    refine ⟨fun r h => ih.1 r (unusedTy.mp h),ih.2.1.ty _,?_⟩
    intro r l ts m
    obtain ⟨us,h,rfl⟩ := storeTy.mp m
    obtain ⟨j,vs,t,u,eq⟩ := ih.2.2 h
    refine ⟨j,_,storeTy.mpr ⟨vs,t,rfl⟩,u,?_⟩
    intro i
    rw [eq]
    simp only [Function.comp_def,← Base.renameAsSubst,Base.renameTwice]
    congr 1; funext j
    unfold skipTy; simp only [Fin.val_castSucc]; split <;> rfl

theorem removePlain (l : n ≤ k) (p : plain w n A) (i) :
    plain (World.specialize w A) k (removeTy A l i) := by
  unfold removeTy
  split
  · intro j; cases j
  split
  · refine staticPlain (d := n) (fun h => h) (specialIssued A) ?_
    exact (staticRename (s := .ty) (fun h => h) _).mpr p
  · intro j; cases j

private theorem removeVisible {ks : Fin (j+1) → Kind} {b : Fin (j+2)}
    (a : Inserted Γ K Δ Θ) (vis : Visible Δ ks b) (lt : n < b.val) :
    Visible Θ (ks ∘ skipTy (k := j) n) ⟨b.val-1,by omega⟩ := by
  intro i
  have h : i.val < b.val-1 := i.isLt
  rw [a.kinds.2.2]
  by_cases l : i.val < n
  · obtain ⟨u,t⟩ := vis ⟨i.val,by omega⟩
    refine ⟨Nat.lt_of_lt_of_le l a.le,?_⟩
    simp only [Function.comp_apply,skipTy,l,↓reduceIte]
    exact t
  obtain ⟨u,t⟩ := vis ⟨i.val+1,by omega⟩
  refine ⟨Nat.lt_of_succ_lt_succ u,?_⟩
  simp only [Function.comp_apply,skipTy,l,↓reduceIte]
  exact t

private theorem removeKinds {ks : Fin (j+1) → Kind} {b : Fin (j+2)}
    (a : Inserted Γ K Δ Θ) (vis : Visible Δ ks b) (lt : n < b.val)
    (live : ∀ t, w[t]? = some .live ↔ ¬ unused Δ t) (arg : Holds g (.kind Γ A K))
    (i : Fin (j+1)) : Holds g (.kind
      (liveEnv (World.specialize w A) (ks ∘ skipTy (k := j) n))
      (removeTy A (by omega : n ≤ j) i) (ks i)) := by
  obtain ⟨ok,ty,m⟩ := liveEnvFacts g (World.specialize w A) (ks ∘ skipTy (k := j) n)
  unfold removeTy
  split
  · rename_i h
    have v := Base.kindVar ok ⟨i.val,by omega⟩
    simp only [ty,Function.comp_apply,skipTy,h,↓reduceIte] at v
    exact v
  split
  · rename_i eq
    have e : ks i = K := by
      obtain ⟨u,x⟩ := vis ⟨i.val,by omega⟩
      exact x.trans (Eq.trans (congrArg Δ.types (Fin.ext (by exact eq))) a.kinds.2.1)
    rw [e]
    refine kindRename arg ok ?_ _ ?_
    · intro r fresh
      exact a.stores.1 r (Classical.byContradiction fun h =>
        (m r).mp (specialLive.mpr ((live r).mpr h)) fresh)
    intro t
    obtain ⟨_,x⟩ := vis ⟨t.val,by omega⟩
    simp only [ty,Function.comp_apply,skipTy,Fin.val_castLE,t.isLt,↓reduceIte]
    exact x.trans (a.kinds.1 t)
  · have gt : n < i.val := by omega
    have v := Base.kindVar ok ⟨i.val-1,by omega⟩
    rw [ty,Function.comp_apply,show skipTy n (⟨i.val-1,by omega⟩ : Fin j) = i from by
      simp only [skipTy,show ¬ i.val-1 < n by omega,↓reduceIte]
      apply Fin.ext; simp; omega] at v
    exact v

theorem Scoped.specialize (s : Scoped g w Δ) (a : Inserted Γ K Δ Θ)
    (arg : Holds g (.kind Γ A K)) (p : plain w n A) :
    Scoped g (World.specialize w A) Θ := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp s
  refine scoped_iff.mpr ⟨fun t => by
    rw [specialLive,live]
    exact not_congr ⟨Stores.includes a.stores.2.2 t,a.stores.2.1 t⟩,?_,?_⟩
  · intro t l ts m i
    obtain ⟨_,us,h,u,eq⟩ := a.stores.2.2 m
    have old := ps _ _ _ h (i.castLE u)
    rw [eq] at old
    refine staticPlain (d := k+1) (fun h => h) (specialIssued A) ?_
    exact (staticRename (s := .ty) (fun h => h) _).mp
      (show plain w (k+1) (renameTy (skipTy n) (ts i)) by rw [Base.renameAsSubst]; exact old)
  intro j ks d xs mem
  obtain ⟨z,h,eq⟩ := List.mem_map.mp mem
  cases z with
  | live => cases eq
  | @retired l as b ys =>
    obtain ⟨vis,cells⟩ := arc _ _ _ _ h
    obtain ⟨_,ty,liveOld⟩ := liveEnvFacts g w as
    have unchanged (le : b.val ≤ n) :
        Visible Θ as b ∧ ∀ B ∈ ys, plain (World.specialize w A) l B ∧
          Holds g (.kind (liveEnv (World.specialize w A) as) B star) := by
      constructor
      · intro i
        have lt := Nat.lt_of_lt_of_le i.isLt le
        obtain ⟨_,x⟩ := vis i
        refine ⟨Nat.lt_of_lt_of_le lt a.le,?_⟩
        simp only [a.kinds.2.2,Function.comp_apply,skipTy,lt,↓reduceIte]
        exact x
      intro B m
      obtain ⟨q,y⟩ := cells B m
      exact ⟨staticPlain (fun h => h) (specialIssued A) q,
        archiveKind y ty fun t u => specialLive.mpr ((liveOld t).mpr u)⟩
    cases l with
    | zero => cases eq; exact unchanged (by omega)
    | succ l =>
      dsimp only at eq
      split at eq
      · rename_i lt
        cases eq
        refine ⟨removeVisible a vis lt,?_⟩
        intro B m
        obtain ⟨C,t,rfl⟩ := List.mem_map.mp m
        obtain ⟨q,y⟩ := cells C t
        have nl : n ≤ j := by omega
        refine ⟨plainSubstTy q (specialIssued A) (removePlain nl p),?_⟩
        obtain ⟨ok,_,liveNew⟩ := liveEnvFacts g (World.specialize w A) (as ∘ skipTy (k := j) n)
        refine kindSubst y ok ?_ (σ := removeTy A nl) ?_
        · intro t fresh
          exact Classical.byContradiction fun u =>
            (liveNew t).mp (specialLive.mpr ((liveOld t).mpr u)) fresh
        · rw [ty]; exact removeKinds a vis lt live arg
      · cases eq; exact unchanged (by omega)

end Languages.SystemFC.WithST
