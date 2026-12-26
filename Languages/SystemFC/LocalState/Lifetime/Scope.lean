import Languages.SystemFC.LocalState.Lifetime.Exit

/-! Paper proof §5. To check retired cell types, extend the sequence of visible and local type
variables with empty stores for all active regions. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
variable {g : WithPrelude source} {n k r t l : Nat} {Γ : Env ops n 0 0}
  {w v : World ops} {ts : Fin l → Ty ops n}

theorem unusedStore {u m} {Γ : Env ops n u m} :
    unused (extendStore Γ r ts) t ↔ t ≠ r ∧ unused Γ t := by
  constructor
  · intro h
    exact ⟨fun e => by subst t; exact h _ _ List.mem_cons_self,
      fun _ _ m => h _ _ (List.mem_cons_of_mem _ m)⟩
  · rintro ⟨ne,u⟩ _ _ m
    rcases List.mem_cons.mp m with e|m
    · exact ne (storeInj e).1
    · exact u _ _ m

def liveEnv (w : World ops) (ks : Fin k → Kind) : Env ops k 0 0 :=
  w.zipIdx.foldl (fun env entry => match entry with
    | (.live,i) => extendStore env i (size := 0) Fin.elim0
    | (.retired ..,_) => env) (typeContext ks)

theorem liveEnvFacts (g : WithPrelude source) (w : World ops) (ks : Fin k → Kind) :
    Holds g (.valid (liveEnv w ks)) ∧ (liveEnv w ks).types = ks ∧
      ∀ r, w[r]? = some .live ↔ ¬ unused (liveEnv w ks) r := by
  generalize hw : w.reverse = l
  rw [← List.reverse_reverse w,hw]
  clear hw w
  induction l with
  | nil =>
    change Holds g (.valid (typeContext ks)) ∧ (typeContext (E := ops) ks).types = ks ∧
      ∀ r, ([] : World ops)[r]? = some .live ↔ ¬ unused (typeContext ks) r
    refine ⟨?_,Base.typeContextTypes _,?_⟩
    · induction k with
      | zero => exact Base.validEmpty
      | succ k ih => rw [Base.typeContextSucc]; exact Base.validTy (ih _) _
    · intro r
      have h := includesOfSupports (Base.supportsTypes (E := ops) ks .empty) r
        (fun _ _ m => nomatch m)
      simp [h]
  | cons x l ih =>
    rw [List.reverse_cons]
    obtain ⟨ok,ty,live⟩ := ih
    have last : unused (liveEnv l.reverse ks) l.length := by
      apply Classical.byContradiction
      intro h
      have bad := (live _).mpr h
      rw [List.getElem?_eq_none (by simp)] at bad
      cases bad
    cases x with
    | live =>
      have e : liveEnv (l.reverse ++ [.live]) ks =
          extendStore (liveEnv l.reverse ks) l.length (size := 0) Fin.elim0 := by
        simp [liveEnv,List.zipIdx_append]
      rw [e]
      refine ⟨emptyStore ok last,ty,?_⟩
      intro i
      rw [unusedStore]
      by_cases lt : i < l.reverse.length
      · rw [List.getElem?_append_left lt,live]
        simp [show i ≠ l.length from by simp at lt; omega]
      rw [List.getElem?_append_right (Nat.le_of_not_gt lt)]
      simp at lt
      have no : unused (liveEnv l.reverse ks) i := by
        apply Classical.byContradiction
        intro h
        have bad := (live _).mpr h
        rw [List.getElem?_eq_none (by simpa)] at bad
        cases bad
      by_cases eq : i = l.length
      · simp [eq]
      · have pos : 1 ≤ i - l.length := by omega
        simp [no,eq,List.getElem?_eq_none (l := [RegionDecl.live (E := ops)]) pos]
    | retired as d xs =>
      have e : liveEnv (l.reverse ++ [.retired as d xs]) ks = liveEnv l.reverse ks := by
        simp [liveEnv,List.zipIdx_append]
      rw [e]
      refine ⟨ok,ty,?_⟩
      intro i
      rw [← live]
      by_cases lt : i < l.reverse.length
      · rw [List.getElem?_append_left lt]
      rw [List.getElem?_append_right (Nat.le_of_not_gt lt),List.getElem?_eq_none (Nat.le_of_not_gt lt)]
      cases i - l.reverse.length <;> simp

def Visible (Γ : Env ops n 0 0) (ks : Fin k → Kind) (d : Fin (k+1)) : Prop :=
  ∀ i : Fin d.val, ∃ h : i.val < n, ks ⟨i.val,by omega⟩ = Γ.types ⟨i.val,h⟩

def Archives (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) : Prop :=
  ∀ k (ks : Fin k → Kind) d xs, RegionDecl.retired ks d xs ∈ w →
    Visible Γ ks d ∧ ∀ A ∈ xs, plain w k A ∧ Holds g (.kind (liveEnv w ks) A star)

def Scoped (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) :=
  World.scoped w (Holds g) Γ

theorem scoped_iff : Scoped g w Γ ↔
    (∀ r, w[r]? = some .live ↔ ¬ unused Γ r) ∧
    (∀ r size (ts : Fin size → Ty ops n), storeSig r size ts ∈ Γ.localDecls →
      ∀ j, plain w n (ts j)) ∧ Archives g w Γ := by
  unfold Scoped World.scoped Archives Visible liveEnv
  simp only [Fin.forall_fin_zero,true_and]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro k
  apply forall_congr'; intro ks
  apply forall_congr'; intro d
  apply forall_congr'; intro xs
  apply imp_congr_right; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro A
  apply imp_congr_right; intro _
  apply and_congr_right; intro _
  apply iff_of_eq
  congr 4
  funext env entry
  rcases entry with ⟨_|_,_⟩ <;> rfl

theorem archiveKind {Δ : Env ops k 0 0} {ks : Fin k → Kind} {A : Ty ops k}
    (a : Holds g (.kind Δ A star)) (types : Δ.types = ks)
    (live : ∀ t, ¬ unused Δ t → w[t]? = some .live) :
    Holds g (.kind (liveEnv w ks) A star) := by
  obtain ⟨ok,eq,m⟩ := liveEnvFacts g w ks
  have inc : Includes Δ (liveEnv w ks) :=
    fun t u => Classical.byContradiction fun h => (m t).mp (live t h) u
  simpa only [Base.renameId] using kindRename a ok inc id (congrFun (eq.trans types.symm))

theorem Scoped.cells (a : Scoped g w (extendStore Γ r ts)) {j} {us : Fin j → Ty ops n}
    (ps : ∀ i, plain w n (us i)) : Scoped g w (extendStore Γ r us) := by
  obtain ⟨live,plain,arc⟩ := scoped_iff.mp a
  refine scoped_iff.mpr ⟨?_,?_,arc⟩
  · intro t; rw [live,unusedStore,unusedStore]
  · intro t l vs m
    rcases List.mem_cons.mp m with e|m
    · cases (storeInj e).2; exact ps
    · exact plain _ _ _ (List.mem_cons_of_mem _ m)

theorem plain_map {d e} (iss : ∀ s, World.issued w s → World.issued v s)
    (look : ∀ {n r i} {A : Ty ops n}, World.lookup w d r i = some A →
      World.lookup v e r i = some A) {i} {x : Tree (SystemFC.ops ⊕ₛ ops).container i}
    (p : plain w d x) : plain v e x := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    have ch := fun j => ih j (plain_child p j)
    rcases a with v|a|a|a
    · cases s <;> intro j <;> cases j
    · cases a <;> exact ch
    · cases a <;> exact ch
    cases a <;> try exact ch
    case run => exact False.elim p
    case region s => exact iss s p
    case loc ρ j =>
      refine ⟨?_,ch ()⟩
      cases ρ with
      | live t => exact iss (.live t) p.1
      | retired t => exact look (r := t) (i := j) p.1

theorem lookup_iff {d i} {A : Ty ops n} : World.lookup w d r i = some A ↔
    ∃ k ks b xs, w[r]? = some (.retired (k := k) ks b xs) ∧ b.val = k ∧ k ≤ d ∧
    ∃ h : k ≤ n, ∃ B, xs[i]? = some B ∧ renameTy (Fin.castLE h) B = A := by
  unfold World.lookup
  constructor
  case mpr =>
    rintro ⟨k,ks,b,xs,e,h,l,u,B,m,rfl⟩
    simp [e,guard,h,l,u,m]
  intro h
  cases a : w[r]? with
  | none => simp [a] at h
  | some z =>
    cases z with
    | live => simp [a] at h
    | @retired k ks b xs =>
      by_cases ok : b.val = k ∧ k ≤ d
      · by_cases l : k ≤ n
        · cases m : xs[i]? with
          | none => simp [a,guard,ok,l,m] at h
          | some B =>
            simp [a,guard,ok,l,m] at h
            exact ⟨k,ks,b,xs,rfl,ok.1,ok.2,l,B,m,h⟩
        · simp [a,guard,ok,l] at h
      · simp [a,guard,ok] at h; cases h

theorem plain_mono {d e} (le : d ≤ e) {i} {x : Tree (SystemFC.ops ⊕ₛ ops).container i}
    (p : plain w d x) : plain w e x := by
  refine plain_map (fun _ => id) ?_ p
  intro _ _ _ _ h
  obtain ⟨k,ks,b,xs,m,a,t,u⟩ := lookup_iff.mp h
  exact lookup_iff.mpr ⟨k,ks,b,xs,m,a,Nat.le_trans t le,u⟩

theorem Scoped.ty (a : Scoped g w Γ) (k : Kind) : Scoped g w (Γ.ty k) := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp a
  refine scoped_iff.mpr ⟨fun t => by rw [live,unusedTy],?_,?_⟩
  · intro t l us mem i
    obtain ⟨ts,m,rfl⟩ := storeTy.mp mem
    apply plain_mono (Nat.le_succ n)
    apply plain_rename (ps _ _ _ m i)
    · exact fun _ => ⟨Nat.le_refl _,Nat.le_succ _⟩
    · exact fun _ _ _ => rfl
  · intro l ks b xs mem
    obtain ⟨vis,cells⟩ := arc l ks b xs mem
    refine ⟨?_,cells⟩
    intro i
    obtain ⟨h,eq⟩ := vis i
    exact ⟨Nat.lt_succ_of_lt h,eq.trans (snoc_castSucc Γ.types k ⟨i.val,h⟩).symm⟩

end Languages.SystemFC.WithST
