import Languages.SystemFC.LocalState.Stack.PlainSubst

/-! Paper proof §5, Lemma 5(iii). Carry a type argument supplied at depth n under further opened
type abstractions and sealed variables. Removing variable n commutes with weakening. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {n k j d r : Nat} {w : World ops} {A : Ty ops n}

def removeTy (A : Ty ops n) (l : n ≤ k) (i : Fin (k+1)) : Ty ops k :=
  if h : i.val < n then tvar ⟨i.val,by omega⟩
  else if _ : i.val = n then renameTy (Fin.castLE l) A
  else tvar ⟨i.val-1,by omega⟩

def skipTy (n : Nat) (i : Fin k) : Fin (k+1) :=
  if i.val < n then i.castSucc else i.succ

theorem removeLast (A : Ty ops n) : removeTy A (Nat.le_refl n) = snoc tvar A := by
  funext i
  cases i using Fin.lastCases with
  | cast i => simp [removeTy,i.isLt,snoc_castSucc]
  | last =>
    simp only [removeTy,Fin.val_last,Nat.lt_irrefl,↓reduceDIte,snoc_last]
    exact Base.renameId _

theorem removeWeak (A : Ty ops n) (l : n ≤ j) (h : j ≤ k) (i : Fin (j+1)) :
    renameTy (Fin.castLE h) (removeTy A l i) =
      removeTy A (Nat.le_trans l h) (i.castLE (Nat.succ_le_succ h)) := by
  unfold removeTy
  simp only [Fin.val_castLE]
  split
  · rfl
  split
  · rw [Base.renameTwice]; rfl
  · rfl

theorem removeUnder (A : Ty ops n) (l : n ≤ k) :
    Base.upTy (removeTy A l) 1 = removeTy A (Nat.le_succ_of_le l) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Base.upTy,joinVec,Fin.addCases_left]
    exact removeWeak A l (Nat.le_succ k) i
  | right i =>
    rw [Base.upTy,joinVec,Fin.addCases_right]
    have eq : (i.natAdd (k+1)).val = k+1 := by simp
    simp only [removeTy,eq,show ¬k+1 < n by omega,show k+1 ≠ n by omega,↓reduceDIte]
    congr 1; exact Fin.ext (by simp)

theorem specialLive : (World.specialize w A)[r]? = some .live ↔ w[r]? = some .live := by
  rw [World.specialize,List.getElem?_map]
  cases w[r]? with
  | none => simp
  | some x =>
    cases x with
    | live => rfl
    | @retired k ks b xs =>
      cases k <;> simp
      split <;> simp

theorem specialOld {ks : Fin k → Kind} {b xs} (m : w[r]? = some (.retired ks b xs))
    (le : b.val ≤ n) : (World.specialize w A)[r]? = some (.retired ks b xs) := by
  cases k <;> simp [World.specialize,m,Nat.not_lt_of_ge le]

theorem specialNew {ks : Fin (k+1) → Kind} {b xs} (m : w[r]? = some (.retired ks b xs))
    (lt : n < b.val) : (World.specialize w A)[r]? =
      some (.retired (ks ∘ skipTy (k := k) n) ⟨b.val-1,by omega⟩
        (xs.map (substTy (removeTy A (by omega : n ≤ k))))) := by
  simp [World.specialize,m,lt,skipTy,Function.comp_def]
  intros; rfl

theorem specialIssued (A : Ty ops n) (s) (h : World.issued w s) :
    World.issued (World.specialize w A) s := by
  cases s with
  | live => exact specialLive.mpr h
  | retired r =>
    obtain ⟨k,ks,b,xs,m⟩ := h
    by_cases le : b.val ≤ n
    · exact ⟨_,_,_,_,specialOld m le⟩
    cases k with
    | zero => omega
    | succ k => exact ⟨_,_,_,_,specialNew m (Nat.lt_of_not_ge le)⟩

theorem specialOuter {i} {x : Tree (SystemFC.ops ⊕ₛ ops).container i}
    (le : d ≤ n) (p : plain w d x) : plain (World.specialize w A) d x := by
  refine plain_map (specialIssued A) ?_ p
  intro _ _ _ _ a
  obtain ⟨k,ks,b,xs,m,eq,h,u⟩ := lookup_iff.mp a
  exact lookup_iff.mpr ⟨k,ks,b,xs,specialOld m (by omega),eq,h,u⟩

private theorem specialLookup {i} {B : Ty ops (k+1)} (l : n ≤ k)
    (m : World.lookup w (k+1) r i = some B) :
    World.lookup (World.specialize w A) k r i = some (substTy (removeTy A l) B) := by
  obtain ⟨j,ks,b,xs,t,eq,h,u,C,c,rfl⟩ := lookup_iff.mp m
  by_cases le : j ≤ n
  · have jk := Nat.le_trans le l
    refine lookup_iff.mpr ⟨j,ks,b,xs,specialOld t (by omega),eq,jk,jk,C,c,?_⟩
    rw [Base.renameAsSubst,Base.renameAsSubst,Base.substComp]
    congr 1
    funext i
    change _ = removeTy A l (i.castLE u)
    simp [removeTy,Nat.lt_of_lt_of_le i.isLt le]
    rfl
  cases j with
  | zero => omega
  | succ j =>
    have nj : n ≤ j := by omega
    have jk : j ≤ k := by omega
    refine lookup_iff.mpr ⟨j,_,_,_,specialNew t (by omega),by simp [eq],jk,jk,
      substTy (removeTy A nj) C,by rw [List.getElem?_map,c]; rfl,?_⟩
    simp only [Base.renameAsSubst,Base.substComp]
    congr 1
    funext x
    rw [← Base.renameAsSubst]
    exact removeWeak A nj jk x

theorem specialMap (A : Ty ops n) (l : n ≤ k) :
    LookupMap w (World.specialize w A) (k+1) k (removeTy A l) := by
  intro j r i B h u m
  have big := lookup_rename m (Fin.castLE h) (Nat.le_refl _) (fun _ _ => rfl)
  have a := specialLookup (A := A) l big
  rw [Base.renameAsSubst,Base.substComp] at a
  exact a

end Languages.SystemFC.WithST
