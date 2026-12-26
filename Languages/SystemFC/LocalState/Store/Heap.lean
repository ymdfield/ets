import Languages.SystemFC.LocalState.Store.Operations

/-! Execution rules of paper proof §6.3. Updates preserve cell types. Allocation weakens all
existing cells and the continuation to the same store declaration. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open Base (appHas castHas coSym renameTm)

variable {g : WithPrelude source} {n r l j : Nat} {Γ Δ : Env ops n 0 0}
  {W : World ops} {A B T s t : Ty ops n} {γ : Co ops n 0}
  {h : Heap ops n 0 0} {x : Tm ops n 0 0} {xs : Fin l → Ty ops n} {ys : Fin j → Ty ops n}

theorem kindCells (a : Holds g (.kind (extendStore Γ r xs) A star))
    (ok : Holds g (.valid (extendStore Γ r ys))) :
    Holds g (.kind (extendStore Γ r ys) A star) := by
  simpa only [Base.renameId] using kindRename a ok replaceCells id (fun _ => rfl)

theorem termStores (ty : Holds g (.has Γ x A)) (p : plain W n x)
    (ok : Holds g (.valid Δ)) (inc : Stores Γ Δ tvar) (types : Δ.types = Γ.types) :
    Holds g (.has Δ x A) := by
  have eq : renameTm id id id x = x := by
    refine Eq.trans ?_ (V.rename_id _ x)
    unfold renameTm
    congr 1
    funext s h; cases s <;> first | contradiction | rfl
  simpa only [Base.renameId,eq] using
    termRename ty p ok id id id inc (congrFun types) (fun i => nomatch i) (fun i => nomatch i)

theorem HeapTyped.update (heap : HeapTyped g Γ r h) {i : Fin h.1}
    (v : Holds g (.has (extendStore Γ r h.2.1) x (h.2.1 i))) :
    HeapTyped g Γ r (ST.update h i x) := by
  refine ⟨heap.1,heap.2.1,?_⟩
  intro k
  change Fin h.1 at k
  simp only [ST.update]
  split
  · subst k; exact v
  · exact heap.2.2 k

theorem HeapTyped.allocate (heap : HeapTyped g Γ r h)
    (cells : ∀ i, plain W n (h.2.2 i)) (p : plain W n x)
    (a : Holds g (.kind (extendStore Γ r h.2.1) A star))
    (v : Holds g (.has (extendStore Γ r h.2.1) x A)) :
    HeapTyped g Γ r (ST.allocate h A x) ∧
    Holds g (.has (extendStore Γ r (snoc h.2.1 A)) (loc (.live r) h.1 A)
      (stref (region (.live r)) A)) := by
  obtain ⟨fresh,base,ks⟩ := validStoreInv heap.2.1
  have ok : Holds g (.valid (extendStore Γ r (snoc h.2.1 A))) := by
    refine .apply (.inr (.inl ⟨.ctxRegion _ _ _ _ Γ r _ fresh,⟨rfl⟩⟩)) ?_
    rintro (i|i)
    · exact Fin.cases base (fun j => nomatch j) i
    change Fin (h.1+1) at i
    change Holds g (.kind (extendStore Γ r (size := 0) Fin.elim0) (snoc h.2.1 A i) star)
    cases i using Fin.lastCases with
    | cast i => simp only [snoc_castSucc]; exact ks i
    | last => simp only [snoc_last]; exact kindCells a (emptyStore base fresh)
  refine ⟨⟨fresh,ok,?_⟩,?_⟩
  · intro i
    change Fin (h.1+1) at i
    cases i using Fin.lastCases with
    | cast i =>
      simp only [ST.allocate,snoc_castSucc]
      exact termStores (heap.2.2 i) (cells i) ok Stores.allocate rfl
    | last =>
      simp only [ST.allocate,snoc_last]
      exact termStores v p ok Stores.allocate rfl
  · have k : Holds g (.kind (extendStore Γ r (snoc h.2.1 A))
        (snoc h.2.1 A (Fin.last h.1)) star) := by rw [snoc_last]; exact kindCells a ok
    simpa only [snoc_last,Fin.val_last] using
      locHas (r := r) (ts := snoc h.2.1 A) (Fin.last h.1) List.mem_cons_self k

private theorem cellEq (co : Holds g (.coEq Γ γ R (stref s A) (stref t B))) :
    Holds g (.coEq Γ (nth 2 γ) R A B) :=
  Base.coNth (E := ops) (h := refHead) (rs := Fin.cases N (fun _ : Fin 1 => R))
    (xs := Fin.cases s (fun _ : Fin 1 => A)) (ys := Fin.cases t (fun _ : Fin 1 => B))
    ⟨_,[],rfl⟩ ⟨(by intro cs eq; cases eq),(by intro k eq; cases eq)⟩ co 1

theorem execRoot {F} {z z' : State ops n 0 0} (wf : PreservationReq g)
    (step : ST.Root (Holds g) F (exec n 0 0 Γ r) z z')
    (p : unstacked W (exec n 0 0 Γ r) z)
    (heap : HeapTyped g Γ r z.1) (ty : Holds g (.has (extendStore Γ r z.1.2.1) z.2 T)) :
    HeapTyped g Γ r z'.1 ∧ Stores (extendStore Γ r z.1.2.1) (extendStore Γ r z'.1.2.1) tvar ∧
      Holds g (.has (extendStore Γ r z'.1.2.1) z'.2 T) := by
  cases step
  case newRef =>
    obtain ⟨rfl,v,a,k⟩ := newInv ty
    obtain ⟨heap',loc⟩ := heap.allocate (fun i => (p.2.1 i).2) (plain_scope.mp (p.2.2 false)) a v
    have ok := heap'.2.1
    have s := kindCells k ok
    exact ⟨heap',Stores.allocate,retHas s (kindRef s (kindCells a ok)) loc⟩
  all_goals
    refine ⟨?_,(fun {_ _ ts} mem => ⟨_,ts,mem,Nat.le_refl _,fun i => (Base.substId (ts i)).symm⟩),?_⟩
    try exact heap
  case bindPure =>
    obtain ⟨rfl,a,f,_⟩ := bindInv ty
    exact appHas f (retInv a).2.1
  case get =>
    rename_i i
    obtain ⟨rfl,v⟩ := getInv ty
    exact retHas (storeKind heap.2.1) (locInv v).2.1 (heap.2.2 i)
  case set =>
    exact heap.update (setInv ty).2.2
  case set =>
    obtain ⟨rfl,v,_⟩ := setInv ty
    exact retHas (storeKind heap.2.1) (termRegular wf v) v
  case castPure =>
    rename_i co
    obtain ⟨_,v,q⟩ := Base.castInv ty
    cases (coUnique q co).2.2
    obtain ⟨k,a⟩ := kindSTInv (coRegular wf co).choose_spec.2
    exact retHas k a (castHas (retInv v).2.1 (resultEq co))
  case castGet =>
    rename_i co
    obtain ⟨rfl,_⟩ := getInv ty
    have k := kindSTInv (termRegular wf ty)
    exact retHas k.1 k.2 (castHas (heap.2.2 _) (cellEq co))
  case castSet =>
    rename_i co
    exact heap.update (castHas (setInv ty).2.2 (coSym (cellEq co)))
  case castSet =>
    obtain ⟨rfl,v,_⟩ := setInv ty
    have k := kindSTInv (termRegular wf ty)
    exact retHas k.1 k.2 v

theorem execAllocation {z z' : State ops n 0 0} {W'}
    (step : ST.Allocation (Holds g) (exec n 0 0 Γ r) (W,z) (W',z'))
    (p : unstacked W (exec n 0 0 Γ r) z)
    (heap : HeapTyped g Γ r z.1) (ty : Holds g (.has (extendStore Γ r z.1.2.1) z.2 T)) :
    HeapTyped g Γ r z'.1 ∧ Stores (extendStore Γ r z.1.2.1) (extendStore Γ r z'.1.2.1) tvar ∧
      Holds g (.has (extendStore Γ r z'.1.2.1) z'.2 T) := by
  cases step
  rename_i co _
  obtain ⟨rfl,v,a,k⟩ := newInv ty
  obtain ⟨heap',loc⟩ := heap.allocate (fun i => (p.2.1 i).2) (plain_scope.mp (p.2.2 false)) a v
  have ok := heap'.2.1
  have state := kindCells k ok
  have cell := kindCells a ok
  exact ⟨heap',Stores.allocate,retHas state (kindRef state cell)
    (castHas loc (stateCong (j := refHead) rfl (storeKind ok) state cell (coCells co ok)))⟩

theorem runHas (heap : HeapTyped g Γ r h)
    (ty : Holds g (.has (extendStore Γ r h.2.1) x (st (region (.live r)) A)))
    (a : Holds g (.kind Γ A star)) : Holds g (.has Γ (closeRun r (h,x)) A) := by
  refine .apply (.inr (.inl ⟨.runTy _ _ _ Γ r _ x A h.2.1 h.2.2,⟨rfl⟩⟩))
    (Fin.cases ?_ (Fin.cases a (fun i => nomatch i)))
  refine .apply (.inr (.inl ⟨.execTy _ _ _ _ Γ r h.2.1 h.2.2 x A heap.1,⟨rfl⟩⟩)) ?_
  rintro (i|i)
  · exact Fin.cases ty (fun j => nomatch j) i
  · exact heap.2.2 i

theorem enterPreserves (fresh : unused Γ r) (ty : Holds g (.has Γ (runST A x) T))
    (p : plain W n x) :
    Holds g (.has Γ (closeRun r (nilHeap,tapp x (region (.live r)))) T) := by
  obtain ⟨rfl,v,a⟩ := runSTInv ty
  have ok := emptyStore (validOfKind a) fresh
  have heap : HeapTyped g Γ r nilHeap := ⟨fresh,ok,fun i => nomatch i⟩
  refine runHas heap ?_ a
  have act := Base.tappHas (termStores v p ok Stores.add rfl) (storeKind (h := nilHeap) ok)
  simpa only [nilHeap,st,bin,Base.substApp,Base.substConstant,substVar,snoc_last,
    Base.substWeak,snoc_castSucc,Base.substId] using act

end Languages.SystemFC.WithST
