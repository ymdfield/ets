import Languages.SystemFC.LocalState.Lifetime.Outer

/-! Paper proof §5, Lemma 5(i, iv). Types and evidence contain no locations, so only issuance of
region names matters. For terms also preserve the matching result for each externally visible
location. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n k d e : Nat} {Γ : Env ops n 0 0} {w v : World ops}

theorem staticRename {s} {γ δ : V.Scope s} {x : (S).Term s γ} (no : ¬ V.sees s .tm)
    (ρ : V.Ren s γ δ) : plain w e (V.rename S ρ x) ↔ plain w d x := by
  suffices aux : ∀ {i} (x : Tree (S).container i), (¬ V.sees i.1 .tm) →
      ∀ {δ} (ρ : V.Ren i.1 i.2 δ), plain w e (V.rename S ρ x) ↔ plain w d x from aux x no ρ
  intro i x
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    intro h δ ρ
    rcases a with y|a
    · cases s <;> constructor <;> intro _ j <;> cases j
    have ch (j) := ih j (fun k => h ((((S).children a).2 j).subset _ k))
      ((V.ren S).lift (((S).children a).2 j) ρ)
    unfold Visibility.rename
    erw [Signature.Action.run_node]
    rcases a with a|a|a
    · cases a <;> exact forall_congr' ch
    · cases a <;> exact forall_congr' ch
    cases a <;> try exact forall_congr' ch
    case region => rfl
    case loc | run => exact False.elim (h trivial)

theorem staticPlain {i} {x : Tree (S).container i} (no : ¬ V.sees i.1 .tm)
    (iss : ∀ t, World.issued w t → World.issued v t) (p : plain w d x) : plain v e x := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    rcases a with y|a
    · cases s <;> intro j <;> cases j
    have ch (j) := ih j (fun k => no ((((S).children a).2 j).subset _ k)) (plain_child p j)
    rcases a with a|a|a
    · cases a <;> exact ch
    · cases a <;> exact ch
    cases a <;> try exact ch
    case region s => exact iss s p
    case loc | run => exact False.elim (no trivial)

theorem enterOld {r : Nat} {x} (h : w[r]? = some x) : (w ++ [.live])[r]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem enterPlain {i} {x : Tree (S).container i} (p : plain w d x) : plain (w ++ [.live]) d x := by
  refine plain_map ?_ ?_ p
  · rintro (r|r) h
    · exact enterOld h
    obtain ⟨_,_,_,_,m⟩ := h
    exact ⟨_,_,_,_,enterOld m⟩
  · intro _ _ _ _ h
    obtain ⟨k,ks,b,xs,m,u⟩ := lookup_iff.mp h
    exact lookup_iff.mpr ⟨k,ks,b,xs,enterOld m,u⟩

theorem Scoped.enter (s : Scoped g w Γ) :
    Scoped g (w ++ [.live]) (extendStore Γ w.length (size := 0) Fin.elim0) := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp s
  refine scoped_iff.mpr ⟨?_,?_,?_⟩
  · intro r
    rw [unusedStore]
    by_cases eq : r = w.length
    · subst r; simp
    rw [show (¬ (r ≠ w.length ∧ unused Γ r)) ↔ ¬ unused Γ r by simp [eq],← live]
    by_cases lt : r < w.length
    · rw [List.getElem?_append_left lt]
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  · intro r l ts mem i
    rcases List.mem_cons.mp mem with eq|old
    · cases (storeInj eq).2; nomatch i
    · exact enterPlain (ps _ _ _ old i)
  · intro j ks b xs mem
    rcases List.mem_append.mp mem with old|bad
    · obtain ⟨vis,cells⟩ := arc _ _ _ _ old
      refine ⟨vis,?_⟩
      intro A m
      obtain ⟨p,a⟩ := cells A m
      obtain ⟨_,ty,h⟩ := liveEnvFacts g w ks
      exact ⟨enterPlain p,archiveKind a ty (fun t u => enterOld ((h t).mpr u))⟩
    · simp at bad

theorem sealLive {r : Nat} : (World.seal w n)[r]? = some .live ↔ w[r]? = some .live := by
  rw [World.seal,List.getElem?_map]
  cases w[r]? with
  | none => simp
  | some x => cases x <;> simp

theorem sealIssued (n) (s) (h : World.issued w s) : World.issued (World.seal w n) s := by
  cases s with
  | live => exact sealLive.mpr h
  | retired r =>
    obtain ⟨k,ks,b,xs,m⟩ := h
    exact ⟨k,ks,⟨min n b.val,by omega⟩,xs,by simp [World.seal,m]⟩

theorem sealPlain {i} {x : Tree (S).container i} (le : d ≤ n) (p : plain w d x) :
    plain (World.seal w n) d x := by
  refine plain_map (sealIssued _) ?_ p
  intro _ _ _ _ a
  obtain ⟨k,ks,b,xs,m,eq,h,u⟩ := lookup_iff.mp a
  refine lookup_iff.mpr ⟨k,ks,⟨min n b.val,by omega⟩,xs,by simp [World.seal,m],?_,h,u⟩
  simp [eq,Nat.min_eq_right (Nat.le_trans h le)]

theorem sealTwice (w : World ops) (le : n ≤ k) :
    World.seal (World.seal w k) n = World.seal w n := by
  rw [World.seal,World.seal,World.seal,List.map_map]
  apply List.map_congr_left
  rintro (_|⟨ks,d,xs⟩) _
  · rfl
  · simp [← Nat.min_assoc,Nat.min_eq_left le]

private theorem sealArchives {Δ : Env ops k 0 0} (a : Archives g w Δ)
    (le : n ≤ k) (eq : ∀ i, Δ.types (Fin.castLE le i) = Γ.types i) :
    Archives g (World.seal w n) Γ := by
  intro j ks d xs mem
  obtain ⟨x,h,e⟩ := List.mem_map.mp mem
  cases x with
  | live => cases e
  | retired as b ys =>
    obtain ⟨vis,cells⟩ := a _ _ _ _ h
    cases e
    constructor
    · intro i
      have lt : i.val < min n b.val := i.isLt
      obtain ⟨u,m⟩ := vis ⟨i.val,by omega⟩
      exact ⟨by omega,m.trans (eq ⟨i.val,by omega⟩)⟩
    · intro A m
      obtain ⟨p,t⟩ := cells _ m
      obtain ⟨_,ty,live⟩ := liveEnvFacts g w ks
      exact ⟨staticPlain (fun h => h) (sealIssued _) p,
        archiveKind t ty (fun r u => sealLive.mpr ((live r).mpr u))⟩

theorem Scoped.sealHere (a : Scoped g w Γ) : Scoped g (World.seal w n) Γ := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp a
  exact scoped_iff.mpr ⟨fun r => sealLive.trans (live r),
    fun _ _ _ m i => sealPlain (Nat.le_refl n) (ps _ _ _ m i),
    sealArchives arc (Nat.le_refl _) (fun _ => rfl)⟩

theorem Scoped.sealTy {k} (a : Scoped g w (Γ.ty k)) : Scoped g (World.seal w n) Γ := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp a
  refine scoped_iff.mpr ⟨fun r => by rw [sealLive,live,unusedTy],?_,
    sealArchives arc (Nat.le_succ n) (snoc_castSucc Γ.types k)⟩
  intro r l ts m i
  have p := ps _ _ _ (storeTy.mpr ⟨ts,m,rfl⟩) i
  apply sealPlain (Nat.le_refl n)
  exact (staticRename (s := .ty) (fun h => h) _).mp p

end Languages.SystemFC.WithST
