import Languages.SystemF.Observation.Context

/-! Determinism of `WithFix` evaluation and term and type β-reduction under closing substitutions. -/
namespace Languages.SystemF.WithFix
open ETS ETS.Binding
local notation "T" => Closed Fix.ops
local notation "Step" => WithFix.dyn.Step ()
local notation "Val" => WithFix.dyn.Final ()

private theorem app_eq {f x g y : T} (h : app f x = app g y) : f = g ∧ x = y :=
  let c := eq_of_heq (Tree.node.inj h).2
  ⟨congrFun c true,congrFun c false⟩

private theorem tapp_eq {f g : T} {A B} (h : tapp f A = tapp g B) : f = g ∧ A = B :=
  let c := eq_of_heq (Tree.node.inj h).2
  ⟨congrFun c true,congrFun c false⟩

theorem val_iff {x : T} : Val x ↔
    ((∃ A b, x = lam A b) ∨ ∃ b, x = tabs b) ∨ x = Fix.fix ∨ ∃ A, x = tapp Fix.fix A := by
  constructor
  · rintro ⟨s,_⟩
    exact Sum.elim (fun h => Or.inl h.down) (fun h => Or.inr h.down) s
  · rintro (h | h)
    · exact .apply (.inl ⟨h⟩) (fun i => nomatch i)
    · exact .apply (.inr ⟨h⟩) (fun i => nomatch i)

private theorem view {i : WithFix.dyn.Mode} {x y : WithFix.dyn.Config i}
    (s : WithFix.dyn.Step i x y) :
    (Root x y ∨ Fix.Root x y) ∨
      ∃ (f : Frame Fix.ops) (a b : T), x = fill f a ∧ y = fill f b ∧ Step a b := by
  cases s with
  | root r => exact .inl r
  | under f h =>
    rcases f with f | f
    · exact .inr ⟨f,_,_,rfl,rfl,h⟩
    · cases f

theorem stop {x y : T} (v : Val x) (s : Step x y) : False := by
  rcases view s with (r | r) | ⟨f,a,b,rfl,rfl,h⟩
  · cases r <;> rcases val_iff.mp v with ((⟨_,_,eq⟩ | ⟨_,eq⟩) | eq | ⟨_,eq⟩) <;>
      try cases (Tree.node.inj eq).1
    cases (Tree.node.inj (tapp_eq eq).1).1
  · cases r; rcases val_iff.mp v with ((⟨_,_,eq⟩ | ⟨_,eq⟩) | eq | ⟨_,eq⟩) <;>
      cases (Tree.node.inj eq).1
  · cases f <;> rcases val_iff.mp v with ((⟨_,_,eq⟩ | ⟨_,eq⟩) | eq | ⟨_,eq⟩) <;>
      try cases (Tree.node.inj eq).1
    have ha : a = Fix.fix := (tapp_eq eq).1
    subst a
    rcases view h with (r | r) | ⟨f,a,b,he,_⟩
    · cases r
    · cases r
    · cases f <;> cases (Tree.node.inj he).1

private theorem head {f : Frame Fix.ops} {a y : T}
    (r : Root (fill f a) y ∨ Fix.Root (fill f a) y) : Val a := by
  apply val_iff.mpr
  generalize eq : fill f a = x at r
  rcases r with r | r <;> cases r <;> cases f <;> try cases (Tree.node.inj eq).1
  all_goals first | cases (app_eq eq).1 | cases (tapp_eq eq).1
  · exact .inl (.inl ⟨_,_,rfl⟩)
  · exact .inl (.inr ⟨_,rfl⟩)
  · exact .inr (.inr ⟨_,rfl⟩)

theorem unique {i : WithFix.dyn.Mode} {x y : WithFix.dyn.Config i}
    (s : WithFix.dyn.Step i x y) : ∀ {z : T}, Step x z → y = z := by
  induction s with
  | root r =>
    intro z t
    rcases view t with u | ⟨f,a,b,eq,_,h⟩
    · change Root _ _ ∨ Fix.Root _ _ at r
      rename_i i x y
      generalize eq : x = a at u
      rcases r with r | r <;> cases r <;> rcases u with u | u <;> cases u <;>
        try cases (Tree.node.inj eq).1
      all_goals
        first | obtain ⟨fn,rfl⟩ := app_eq eq | obtain ⟨fn,rfl⟩ := tapp_eq eq
        try cases (Tree.node.inj fn).1
      · cases congrFun (eq_of_heq (Tree.node.inj fn).2) false; rfl
      · cases congrFun (eq_of_heq (Tree.node.inj fn).2) (); rfl
      · cases (tapp_eq fn).2; rfl
    · subst_vars; exact False.elim (stop (head r) h)
  | @under _ _ x y f h ih =>
    intro z t
    rcases f with f | f
    · rcases view t with r | ⟨g,a,b,eq,rfl,u⟩
      · exact False.elim (stop (head (f := f) r) h)
      · change fill f x = fill g a at eq
        cases f <;> cases g <;> try cases (Tree.node.inj eq).1
        · obtain ⟨rfl,rfl⟩ := app_eq eq
          cases ih u; rfl
        · obtain ⟨rfl,rfl⟩ := tapp_eq eq
          cases ih u; rfl
    · cases f

variable {m : Nat}

/-- β-reduction of an open term yields one reduction step under any closing substitution. -/
theorem close_beta {n} (θ : Fin n → Ty Fix.ops 0) (s : Fin m → T)
    (A : Ty Fix.ops n) (b : Tm Fix.ops n (m+1)) (x : Tm Fix.ops n m) :
    Step (subst θ s (app (lam A b) x)) (subst θ s (subst tvar (snoc var x) b)) := by
  rw [parts.subst_app,parts.subst_lam,addCases_one]
  have eq : subst tvar (fun _ : Fin 1 => subst θ s x)
      (subst θ (snoc (fun i => rename id Fin.castSucc (s i)) (var 0)) b) =
      subst θ s (subst tvar (snoc var x) b) := by
    unfold subst
    rw [TwoLevel.subst_subst,TwoLevel.subst_subst]
    congr 1
    apply Prod.ext
    · exact funext fun _ => funext fun i => parts.subst_id (θ i)
    funext i
    cases i using Fin.lastCases with
    | last => simp only [TwoLevel.ss,snoc_last]; rfl
    | cast i =>
      simp only [TwoLevel.ss,snoc_castSucc,rename]
      erw [TwoLevel.subst_rename]
      refine Eq.trans ?_ (TwoLevel.subst_id _ (s i))
      congr 1
      exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  rw [← eq]; exact .root (.inl (.beta _ _ _))

theorem close_typeBeta {n} (θ : Fin n → Ty Fix.ops 0) (s : Fin m → T)
    (b : Tm Fix.ops (n+1) m) (A : Ty Fix.ops n) :
    Step (subst θ s (tapp (tabs b) A)) (subst θ s (subst (snoc tvar A) var b)) := by
  rw [parts.subst_tapp,parts.subst_tabs]
  have eq : subst (snoc tvar (substTy θ A)) Fin.elim0
      (subst (parts.liftSub θ) (fun i => rename Fin.castSucc id (s i)) b) =
      subst θ s (subst (snoc tvar A) var b) := by
    unfold subst
    rw [TwoLevel.subst_subst,TwoLevel.subst_subst]
    congr 1
    apply Prod.ext
    · funext u i
      cases i using Fin.lastCases with
      | cast i =>
        simp only [TwoLevel.ss,Parts.liftSub,addCases_one,snoc_castSucc]
        change substTy (snoc tvar (substTy θ A)) (renameTy Fin.castSucc (θ i)) = θ i
        simp only [parts.subst_rename,snoc_castSucc,parts.subst_id]
      | last => simp only [TwoLevel.ss,Parts.liftSub,addCases_one,snoc_last]; rfl
    funext i
    simp only [TwoLevel.ss,rename]
    erw [TwoLevel.subst_rename]
    refine Eq.trans ?_ (TwoLevel.subst_id _ (s i))
    congr 1
    exact Prod.ext (funext fun _ => funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j)
  rw [← eq]; exact .root (.inl (.typeBeta _ _))

end Languages.SystemF.WithFix
