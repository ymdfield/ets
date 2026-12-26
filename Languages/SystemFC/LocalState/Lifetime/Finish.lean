import Languages.SystemFC.LocalState.Lifetime.Scope

/-! Paper proof §5, Lemma 5(ii). Types in retired declarations may also contain outer region
names. Apply the same replacement to all old and new cell types and form types using only
remaining region names. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n k r t l d : Nat} {Γ : Env ops n 0 0}
  {w : World ops} {ks : Fin n → Kind} {ts : Fin l → Ty ops n}

theorem finishLive : (World.finish w r ks ts)[t]? = some .live ↔ t ≠ r ∧ w[t]? = some .live := by
  rw [World.finish,List.getElem?_map,List.getElem?_set]
  by_cases e : r = t
  · subst t; simp
  simp only [e,↓reduceIte,ne_eq,Ne.symm e,true_and,not_false_eq_true]
  cases w[t]? with
  | none => simp
  | some x => cases x <;> simp

theorem finishHere (live : w[r]? = some .live) :
    (World.finish w r ks ts)[r]? =
    some (.retired ks (Fin.last n) ((List.ofFn ts).map (retire r))) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp live
  simp [World.finish,lt]

theorem finishOld {as : Fin k → Kind} {b xs} (live : w[r]? = some .live)
    (e : w[t]? = some (.retired as b xs)) :
    (World.finish w r ks ts)[t]? = some (.retired as b (xs.map (retire r))) := by
  have ne : r ≠ t := by rintro rfl; rw [live] at e; cases e
  simp [World.finish,ne,e]

theorem finishLookup {i} {A : Ty ops k} (live : w[r]? = some .live)
    (a : World.lookup w d t i = some A) :
    World.lookup (World.finish w r ks ts) d t i = some (retire r A) := by
  obtain ⟨j,as,b,xs,e,h,l,u,B,m,rfl⟩ := lookup_iff.mp a
  exact lookup_iff.mpr ⟨j,as,b,_,finishOld live e,h,l,u,retire r B,
    by rw [List.getElem?_map,m]; rfl,(retireTyRename ..).symm⟩

theorem finishStatic {i} {x : Tree (S).container i} (live : w[r]? = some .live)
    (static : ¬ V.sees i.1 .tm) (p : plain w d x) :
    plain (World.finish w r ks ts) d (retire r x) := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    rcases a with v|a
    · cases s <;> intro j <;> cases j
    have ch (j) := ih j (fun h => static ((((S).children a).2 j).subset _ h)) (plain_child p j)
    rcases a with a|a|a
    · cases a <;> exact ch
    · cases a <;> exact ch
    cases a <;> try exact ch
    case run | loc => exact False.elim (static trivial)
    case region s =>
      cases s with
      | live t =>
        change World.issued (World.finish w r ks ts) (if t = r then .retired t else .live t)
        split
        · subst t; exact ⟨_,_,_,_,finishHere live⟩
        · exact finishLive.mpr ⟨by assumption,p⟩
      | retired t =>
        obtain ⟨_,_,_,_,e⟩ := p
        exact ⟨_,_,_,_,finishOld live e⟩

private theorem removed {u m} (Δ : Env ops k u m) : unused (retireEnv r Δ) r := by
  induction Δ with
  | empty => intro _ _ mem; cases mem
  | ty _ _ ih => exact unusedTy.mpr ih
  | co _ _ ih | tm _ _ ih => exact ih
  | localDecl Δ a ih =>
    obtain ⟨t,j,us,rfl⟩ := localStore a
    change unused (retireEnv r (extendStore Δ t us)) r
    by_cases e : t = r
    · subst t; rw [retireOwn]; exact ih
    rw [retireOther r e,unusedStore]; exact ⟨Ne.symm e,ih⟩

private theorem finishKind {Δ : Env ops k 0 0} {as : Fin k → Kind} {A : Ty ops k}
    (a : Holds g (.kind Δ A star)) (ty : Δ.types = as)
    (live : ∀ t, ¬ unused Δ t → w[t]? = some .live) :
    Holds g (.kind (liveEnv (World.finish w r ks ts) as) (retire r A) star) := by
  apply archiveKind (retireKind r a) ((retireLookups r Δ).1.trans ty)
  intro t h
  exact finishLive.mpr ⟨by rintro rfl; exact h (removed Δ),live t (fun u => h (retireUnused r u))⟩

theorem Scoped.finish (s : Scoped g w (extendStore Γ r ts))
    (ok : Holds g (.valid (extendStore Γ r ts))) :
    Scoped g (World.finish w r Γ.types ts) Γ := by
  obtain ⟨live,ps,arc⟩ := scoped_iff.mp s
  obtain ⟨fresh,base,kinds⟩ := validStoreInv ok
  have here := (live r).mpr (fun u => u _ _ List.mem_cons_self)
  refine scoped_iff.mpr ⟨?_,?_,?_⟩
  · intro t
    rw [finishLive,live,unusedStore]
    by_cases e : t = r
    · subst t; simp [fresh]
    simp [e]
  · intro t j us m i
    have p := finishStatic (ks := Γ.types) (ts := ts) here (by exact fun h => h)
      (ps _ _ us (List.mem_cons_of_mem _ m) i)
    have fixed := congrArg Env.localDecls (retireEnvFixed r base fresh)
    have ne : t ≠ r := by rintro rfl; exact fresh _ _ m
    have mem := retireMember r ne m
    rw [fixed] at mem
    have eq := storeUnique base mem m
    have same : (fun i => retire r (us i)) = us := eq_of_heq (Sigma.mk.inj eq).2
    exact congrFun same i ▸ p
  · intro j as b xs m
    obtain ⟨x,mem,e⟩ := List.mem_map.mp m
    cases x with
    | live => cases e
    | retired ys c zs =>
      cases e
      rcases List.mem_or_eq_of_mem_set mem with old|new
      · obtain ⟨vis,cells⟩ := arc _ _ _ _ old
        refine ⟨vis,?_⟩
        intro A h
        obtain ⟨B,m,rfl⟩ := List.mem_map.mp h
        obtain ⟨p,a⟩ := cells _ m
        obtain ⟨_,ty,existsLive⟩ := liveEnvFacts g w as
        exact ⟨finishStatic here (fun h => h) p,finishKind a ty (fun t => (existsLive t).mpr)⟩
      · cases new
        refine ⟨fun i => ⟨i.isLt,rfl⟩,?_⟩
        intro A h
        obtain ⟨B,m,rfl⟩ := List.mem_map.mp h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
        refine ⟨finishStatic here (fun h => h) (ps r l ts List.mem_cons_self i),
          finishKind (kinds i) rfl ?_⟩
        intro t h
        apply (live t).mpr
        rw [unusedStore] at h ⊢
        exact h

end Languages.SystemFC.WithST
