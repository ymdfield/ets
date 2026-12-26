import Languages.SystemF.LocalState.Equivalence

/-! The two equations of Theorem 2. Weaken closed terms to enter `Λs` and `λr`; only term variable
renaming survives erasure. Neither `u` nor `v` need converge. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST ST.Erased Region
local notation "ap" => Untyped.app
local notation "Σᵤ" => (Untyped.ops ⊕ₛ target)

private theorem public_ren : publicParts.Cases publicParts.Renaming := by
  rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,a,⟨rfl⟩⟩) _ _ p k Δ ρ r _
  · have h : renameTy ρ (Fix.scheme (E := source)) = Fix.scheme := by
      unfold Fix.scheme
      rw [publicParts.rename_all,publicParts.rename_arr,publicParts.rename_arr]
      let X := tvar (E := source) (Parts.liftRen ρ (Fin.last n))
      change all (arr (arr X X) X) = _
      unfold X
      have e : Parts.liftRen ρ (Fin.last n) = Fin.last p := by
        simp only [Parts.liftRen,addCases_one,snoc_last]; rfl
      rw [e]
    have e : rename ρ r (Fix.fix (E := source)) = Fix.fix := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [h,e]
    exact .apply (.inr (.inl ⟨_,_,_,⟨rfl⟩⟩)) (fun i => nomatch i)
  · have e : rename ρ r (ST.op (E := source) a) = ST.op a := by
      apply congrArg (Tree.node _); funext j; cases j
    rw [e,publicParts.rename_rename,show (fun i : Fin 0 => ρ (Fin.elim0 i)) = Fin.elim0
      from funext fun i => nomatch i]
    exact .apply (.inr (.inr ⟨_,_,_,a,⟨rfl⟩⟩)) (fun i => nomatch i)

namespace Public

def runPure (A : Ty source 0) (u : Closed source) : Closed source :=
  runST A (tabs (ST.ret (tvar 0) (renameTy Fin.castSucc A) (rename Fin.castSucc Fin.elim0 u)))

def runWriteRead (A : Ty source 0) (u v : Closed source) : Closed source :=
  let s := tvar (E := source) (n := 1) 0
  let B := renameTy Fin.castSucc A
  runST A (tabs (ST.bindM s (stref s B) B (ST.newSTRef s B (rename Fin.castSucc Fin.elim0 u))
    (lam (stref s B) (ST.bindM s unitTy B (ST.writeSTRef s B (var 0) (rename Fin.castSucc Fin.elim0 v))
      (lam unitTy (ST.readSTRef s B (var 0)))))))

variable {A : Ty source 0} {u v : Closed source}

private theorem weaken {m} (Δ : Env source 1 m) (h : Typed u A) :
    publicParts.Has Δ (rename Fin.castSucc Fin.elim0 u) (renameTy Fin.castSucc A) :=
  publicParts.rename_has public_ren (source_iff.mp h) Δ _ _ (fun i => nomatch i)

theorem typed_runPure (hu : Typed u A) : Typed (runPure A u) A := by
  apply source_iff.mpr
  apply Public.run
  have c := prim (publicParts.weaken (Fin.elim0 : Env source 0 0)) .pure
  rw [scheme] at c
  have a := publicParts.specialize (publicParts.specialize c (tvar 0)) (renameTy Fin.castSucc A)
  rw [publicParts.subst_arr,subST] at a
  exact publicParts.appTy a (weaken _ hu)

theorem typed_runWriteRead (hu : Typed u A) (hv : Typed v A) :
    Typed (runWriteRead A u v) A := by
  let s := tvar (E := source) (n := 1) 0
  let B := renameTy Fin.castSucc A
  let Γ := publicParts.weaken (Fin.elim0 : Env source 0 0)
  let Δ := snoc Γ (stref s B)
  let Ξ := snoc Δ unitTy
  have put := prim Δ .writeSTRef
  have get := prim Ξ .readSTRef
  rw [scheme] at put
  rw [scheme] at get
  have w := publicParts.specialize (publicParts.specialize put s) B
  have r := publicParts.specialize (publicParts.specialize get s) B
  simp only [publicParts.subst_arr,subRef,subST,subUnit] at w r
  have write := publicParts.appTy (publicParts.appTy w (publicParts.varTy Δ 0)) (weaken Δ hv)
  have read := publicParts.appTy r (publicParts.varTy Ξ 0)
  exact source_iff.mpr (Public.run (bind (new s (weaken Γ hu))
    (publicParts.lamTy (bind write (publicParts.lamTy read)))))

end Public

private theorem compile_weak {m} (u : Closed source) :
    compile (rename Fin.castSucc (Fin.elim0 : Fin 0 → Fin m) u) =
      Untyped.rename Fin.elim0 (compile u) := by
  unfold compile
  erw [TwoLevel.extendRight_rename ST.Runtime.ops (s := .tm)
    (γ := (fun _ => 0,0)) (δ := (fun _ => 1,m)) ((fun _ => Fin.castSucc),Fin.elim0) u]
  exact erase_rename Fin.castSucc Fin.elim0 _

private theorem weight_rename {i} (t : Tree Σᵤ.container i) :
    ∀ {δ} (ρ : TwoLevel.Ren i.1 i.2 δ), weight (TwoLevel.rename Σᵤ ρ t) = weight t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    intro δ ρ
    cases s
    · rcases a with a | a | a | a <;> first | rfl | cases a
    rcases a with a | a | a | a
    · rfl
    · cases a
      · exact congrArg (· + 1) (ih () _)
      · exact congrArg (· + 1) (congr (congrArg Nat.add (ih true _)) (ih false _))
    · cases a; rfl
    · cases a <;> try rfl
      case seq => exact congrArg (· + 1) (congr (congrArg Nat.add (ih true _)) (ih false _))
      case run => exact congrArg (· + 1) (ih none _)

private theorem compile_outer (u : Closed source) :
    compile (rename Fin.castSucc (Fin.elim0 : Fin 0 → Fin 0) u) = compile u := by
  rw [compile_weak,show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => nomatch i]
  exact TwoLevel.rename_id Σᵤ (compile u)

variable {A : Ty source 0} {u v : Closed source}

theorem run_pure_equiv (hu : Typed u A) : Contextual A (Public.runPure A u) u := by
  refine local_equiv (Public.typed_runPure hu) (p := Erased.ret (compile u)) ?_
    ⟨issued.compile u,?_,fun n => .cons (.root (.inr (.exit _ _ _ _))) .refl⟩
  · change ap _ (Erased.ret (compile (rename Fin.castSucc Fin.elim0 u))) = _
    rw [compile_outer]; rfl
  · simp only [Erased.ret,weight_app]; omega

theorem run_write_read_equiv (hu : Typed u A) (hv : Typed v A) :
    Contextual A (Public.runWriteRead A u v) v := by
  let b : Erased.Term 1 := ap (ap (Erased.op .bind)
    (ap (ap (Erased.op .writeSTRef) (Untyped.var 0)) (Untyped.rename Fin.elim0 (compile v))))
    (Untyped.lam (ap (Erased.op .readSTRef) (Untyped.var 0)))
  refine local_equiv (Public.typed_runWriteRead hu hv)
    (p := Erased.bindM (Erased.newSTRef (compile u)) (Untyped.lam b)) ?_ ⟨issued.compile v,?_,?_⟩
  · change ap _ (Erased.bindM (Erased.newSTRef (compile (rename Fin.castSucc Fin.elim0 u)))
      (Untyped.lam (ap (ap (Erased.op .bind) (ap (ap (Erased.op .writeSTRef) (Untyped.var 0))
        (compile (rename Fin.castSucc Fin.elim0 v)))) _))) = _
    rw [compile_outer,compile_weak]; rfl
  · have eq : weight (Untyped.rename (k := 1) Fin.elim0 (compile v)) = weight (compile v) :=
      weight_rename (compile v) (δ := (fun _ => 0,1)) ((fun _ => id),Fin.elim0)
    rw [Erased.bindM,weight_app,weight_app,show weight (Untyped.lam b) = weight b + 1 from rfl]
    simp only [b,weight_app,eq]; omega
  · intro n
    have s := Local.allocate (n+1) n (compile u) b
    have back : ((fun _ : Fin 1 => loc (m := 0) n 0) ∘ (Fin.elim0 : Fin 0 → Fin 1)) =
        Untyped.var := funext fun i => nomatch i
    simp only [b,subst_app,subst_op,Untyped.subst_rename,back,Untyped.subst_lam] at s
    rw [show Untyped.subst Untyped.var (compile v) = compile v from TwoLevel.subst_id Σᵤ (compile v)] at s
    let k : Erased.Term 1 := ap (Erased.op .readSTRef)
      (Untyped.rename Fin.castSucc (loc (m := 0) n 0))
    have w := (Local.write (n+1) n (compile u) (compile v)).under (D := WithST.dyn)
      (j := .exec n) (.inr (.underBind n (Untyped.lam k)))
    have r := Local.beta (n+1) k (Erased.op .unitVal)
    rw [show k = ap _ _ from rfl,subst_app,subst_op,Untyped.subst_rename,subst_loc] at r
    have t := s.trans (w.trans (.cons (.root (.inr (.bindPure _ _ _ _ _)))
      (.cons (Local.ordinary _ _ r) (Local.read (n+1) n (Local.cell (compile v)) 0))))
    exact (t.under (D := WithST.dyn) (j := .eval) (.inr (.underRun n))).trans
      (.cons (.root (.inr (.exit _ _ _ _))) .refl)

end Languages.SystemF.WithST
