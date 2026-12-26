import Languages.SystemFC.LocalState.Lifetime.Finish

/-! Under binders, locations of the exiting region have types weakened from store declarations.
Weaken type annotations under type abstractions and in each branch while preserving the
matching depth. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n u m d r l b c a : Nat} {Γ : Env ops n u m}
  {w v : World ops} {ks : Fin n → Kind} {ts : Fin l → Ty ops n}

private def Recorded (v : World ops) (d r : Nat) (Γ : Env ops n u m) : Prop :=
  ∀ {j} {ys : Fin j → Ty ops n}, storeSig r j ys ∈ Γ.localDecls →
    ∀ i, World.lookup v d r i.val = some (retire r (ys i))

private theorem Recorded.ty (a : Recorded v d r Γ) (le : d ≤ n) (k) :
    Recorded v d r (Γ.ty k) := by
  intro j ys mem i
  obtain ⟨xs,h,rfl⟩ := storeTy.mp mem
  rw [retireTyRename]
  exact lookup_rename (a h i) Fin.castSucc (Nat.le_succ_of_le le) (fun _ _ => rfl)

private theorem Recorded.branch (h : Recorded v d r Γ) (le : d ≤ n)
    {s : KDecl ops l b c a} {xs : Fin l → Ty ops n} :
    Recorded v d r (branchEnv Γ s xs) := by
  intro j ys mem i
  obtain ⟨us,m,rfl⟩ := storeBlock.mp mem
  rw [retireTyRename]
  exact lookup_rename (h m i) (Fin.castAdd b) (Nat.le_add_right_of_le le) (fun _ _ => rfl)

private def Returned (w v : World ops) (d r : Nat) : Judgment ops → Prop
  | @Judgment.has _ n _ _ Γ x _ =>
    d ≤ n → Recorded v d r Γ → plain w d x → plain v d (retire r x)
  | _ => True

private theorem finishChild {s} {γ δ : V.Scope s} {x : (S).Term s γ} {e : γ = δ}
    (p : plain v d (retire r x)) : plain v d (retire r (inScope x e)) := by cases e; exact p

private theorem returnCases (live : w[r]? = some .live) :
    IC.Cases (rules g) (rules g) (Returned w (World.finish w r ks ts) d r) := by
  have st {i} {x : Tree (S).container i} (static : ¬ V.sees i.1 .tm) (p : plain w d x) :=
    finishStatic (ks := ks) (ts := ts) live static p
  refine staticCases ?_ ?_
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
    all_goals intro le recd p
    case tmVar => exact fun j => nomatch j
    case tmData => exact fun j => nomatch j
    case tmAbs =>
      rintro (_|_)
      · exact finishChild (ih (0 : Fin 1) le recd (plain_scope.mp (p false)))
      · exact st (fun h => h) (p true)
    case tmApp =>
      rintro (_|_)
      · exact finishChild (ih (1 : Fin 2) le recd (plain_scope.mp (p false)))
      · exact finishChild (ih (0 : Fin 2) le recd (plain_scope.mp (p true)))
    case tmTAbs =>
      rintro ⟨⟩
      exact finishChild (ih (0 : Fin 1) (Nat.le_succ_of_le le) (recd.ty le _) (plain_scope.mp (p ())))
    case tmTApp | tmCApp | tmCast =>
      rintro (_|_)
      · exact st (fun h => h) (p false)
      · exact finishChild (ih (0 : Fin 2) le recd (plain_scope.mp (p true)))
    case tmCAbs =>
      rintro (j|⟨⟩)
      · cases j
        · exact st (fun h => h) (p (.inl false))
        · exact st (fun h => h) (p (.inl true))
      · exact finishChild (ih (0 : Fin 1) le recd (plain_scope.mp (p (.inr ()))))
    case tmCase =>
      rintro ((_ | _)|i)
      · exact finishChild (ih (.inl (0 : Fin 2)) le recd (plain_scope.mp (p (.inl false))))
      · exact st (fun h => h) (p (.inl true))
      · exact finishChild (ih (.inr i) (Nat.le_add_right_of_le le) (recd.branch le)
          (plain_scope.mp (p (.inr i))))
    case tmContra =>
      rintro (_|_)
      · exact st (fun h => h) (p false)
      · exact st (fun h => h) (p true)
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
    all_goals intro le recd p
    case runTy => exact False.elim p
    case primTy => exact fun j => nomatch j
    case locTy =>
      rename_i i _ _ _ Γ t ys mem
      rw [retireLoc]
      split <;> refine ⟨?_,plain_scope.mpr (st (fun h => h) (plain_scope.mp p.2))⟩
      · subst t
        exact (recd mem i).trans (congrArg some Base.scopeRoundTrip.symm)
      · exact finishLive.mpr ⟨by assumption,p.1⟩
    case retiredLocTy =>
      rename_i u m t i Γ A
      rw [show retire r (loc (u := u) (m := m) (.retired t) i A) =
        loc (.retired t) i (retire r A) by retireChildren]
      refine ⟨?_,plain_scope.mpr (st (fun h => h) (plain_scope.mp p.2))⟩
      have h : World.lookup w d t i = some A := p.1.trans (congrArg some Base.scopeRoundTrip)
      exact (finishLookup live h).trans (congrArg some Base.scopeRoundTrip.symm)
    case getTy =>
      rintro (j|⟨⟩)
      · exact st (fun h => h) (p (.inl j))
      · exact finishChild (ih (0 : Fin 1) le recd (plain_scope.mp (p (.inr ()))))
    case setTy =>
      rintro (j|(_|_))
      · exact st (fun h => h) (p (.inl j))
      · exact finishChild (ih (1 : Fin 2) le recd (plain_scope.mp (p (.inr false))))
      · exact finishChild (ih (0 : Fin 2) le recd (plain_scope.mp (p (.inr true))))
    case seqTy =>
      rintro (_|_)
      · exact finishChild (ih (1 : Fin 2) le recd (plain_scope.mp (p false)))
      · exact finishChild (ih (0 : Fin 2) le recd (plain_scope.mp (p true)))

theorem finishReturn {x A} (live : w[r]? = some .live)
    (a : Holds g (.has (extendStore Γ r ts) x A)) (p : plain w n x) :
    plain (World.finish w r Γ.types ts) n (retire r x) := by
  refine (returnCases (g := g) (ks := Γ.types) (ts := ts) (d := n) live).derive a
    (Nat.le_refl _) ?_ p
  intro j ys mem i
  cases storeUnique (validOfHas a) mem (ts := ys) (us := ts) List.mem_cons_self
  refine lookup_iff.mpr ⟨n,Γ.types,_,_,finishHere live,rfl,Nat.le_refl _,Nat.le_refl _,
    retire r (ts i),?_,?_⟩
  · simp [i.isLt]
  · exact Base.renameId _

theorem finishUnused {j} {ks : Fin j → Kind} {ts : Fin l → Ty ops j} {x A}
    (live : w[r]? = some .live) (fresh : unused Γ r)
    (a : Holds g (.has Γ x A)) (le : d ≤ n) (p : plain w d x) :
    plain (World.finish w r ks ts) d (retire r x) :=
  (returnCases (g := g) (ks := ks) (ts := ts) (d := d) live).derive a
    le (fun h => False.elim (fresh _ _ h)) p

end Languages.SystemFC.WithST
