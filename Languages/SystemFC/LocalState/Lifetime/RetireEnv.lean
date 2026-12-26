import Languages.SystemFC.LocalState.Lifetime.Retire

/-! Remove only the exiting region's declaration and apply `retire` to types in all remaining
declarations. This is the identity on well-formed contexts not declaring that region. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (manyTy manyCo manyTm block upTy)
variable {g : WithPrelude source} {n u m p b c d t l : Nat} {Γ : Env ops n u m}
  {ts : Fin l → Ty ops n} (r : Nat)

private def storeName (d : LocalDecl ops n) : Nat :=
  match d with
  | .node (.inl v) _ => nomatch v.1.down
  | .node (.inr (.inr (.inl (.storeSig t _)))) _ => t

def retireEnv : ∀ {n u m}, Env ops n u m → Env ops n u m
  | _,_,_,.empty => .empty
  | _,_,_,.ty Γ k => .ty (retireEnv Γ) k
  | _,_,_,.tm Γ A => .tm (retireEnv Γ) (retire r A)
  | _,_,_,.co Γ q => .co (retireEnv Γ) (q.map (retire r))
  | _,_,_,.localDecl Γ a =>
    if storeName a = r then retireEnv Γ else .localDecl (retireEnv Γ) (retire r a)

theorem retireOwn : retireEnv r (extendStore Γ r ts) = retireEnv r Γ := by
  simp [extendStore,retireEnv,show storeName (storeSig r l ts) = r from rfl]

theorem retireOther (ne : t ≠ r) : retireEnv r (extendStore Γ t ts) =
    extendStore (retireEnv r Γ) t (fun i => retire r (ts i)) := by
  simp only [extendStore,retireEnv,show storeName (storeSig t l ts) = t from rfl,ne,↓reduceIte]
  congr 1
  apply congrArg (Tree.node _)
  funext i; exact retire_scope ..

theorem retireLookups (Γ : Env ops n u m) :
    (retireEnv r Γ).types = Γ.types ∧
    (∀ i, (retireEnv r Γ).cos i = (Γ.cos i).map (retire r)) ∧
    (∀ i, (retireEnv r Γ).terms i = retire r (Γ.terms i)) := by
  induction Γ with
  | empty => exact ⟨rfl,(fun i => nomatch i),fun i => nomatch i⟩
  | localDecl Γ a ih => rw [retireEnv]; split <;> exact ih
  | ty Γ k ih =>
    simp only [retireEnv,Env.types,Env.cos,Env.terms,ih.1,ih.2.1,ih.2.2,Eqn.map,retireTyRename]
    exact ⟨trivial,(fun _ => trivial),fun _ => trivial⟩
  | tm Γ A ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    intro i; cases i using Fin.lastCases <;>
      simp only [retireEnv,Env.terms,snoc_last,snoc_castSucc,ih.2.2]
  | co Γ q ih =>
    refine ⟨ih.1,?_,ih.2.2⟩
    intro i; cases i using Fin.lastCases <;>
      simp only [retireEnv,Env.cos,snoc_last,snoc_castSucc,ih.2.1]

theorem retireMember (ne : t ≠ r) (mem : storeSig t l ts ∈ Γ.localDecls) :
    storeSig t l (fun i => retire r (ts i)) ∈ (retireEnv r Γ).localDecls := by
  induction Γ with
  | empty => cases mem
  | tm _ _ ih | co _ _ ih => exact ih mem
  | ty Γ k ih =>
    obtain ⟨us,m,rfl⟩ := storeTy.mp mem
    exact storeTy.mpr ⟨_,ih m,by simp only [retireTyRename]⟩
  | localDecl Γ a ih =>
    obtain ⟨s,j,us,rfl⟩ := localStore a
    change _ ∈ (retireEnv r (extendStore Γ s us)).localDecls
    rcases List.mem_cons.mp mem with e|m
    · obtain ⟨rfl,eq⟩ := storeInj e
      cases eq
      rw [retireOther r ne]; exact List.mem_cons_self
    · rw [extendStore,retireEnv]; split
      · exact ih m
      · exact List.mem_cons_of_mem _ (ih m)

theorem retireUnused (fresh : unused Γ t) : unused (retireEnv r Γ) t := by
  induction Γ with
  | empty => intro _ _ m; cases m
  | tm _ _ ih | co _ _ ih => exact ih fresh
  | ty _ _ ih => exact unusedTy.mpr (ih (unusedTy.mp fresh))
  | localDecl Γ a ih =>
    obtain ⟨s,j,us,rfl⟩ := localStore a
    have old := ih (fun _ _ m => fresh _ _ (List.mem_cons_of_mem _ m))
    change unused (retireEnv r (extendStore Γ s us)) t
    by_cases e : s = r
    · subst s; rw [retireOwn]; exact old
    rw [retireOther r e]
    intro _ _ m
    rcases List.mem_cons.mp m with eq|m
    · cases (storeInj eq).1; exact fresh _ _ List.mem_cons_self
    · exact old _ _ m

theorem retireBlock (ks : Fin b → Kind) (qs : Fin c → Eqn ops (n+b)) (as : Fin d → Ty ops (n+b)) :
    retireEnv r (block Γ ks qs as) = block (retireEnv r Γ) ks
      (fun i => (qs i).map (retire r)) (fun i => retire r (as i)) := by
  induction d with
  | succ d ih => exact congrArg (fun Δ => Env.tm Δ _) (ih (fun i => as i.castSucc))
  | zero =>
    change retireEnv r (manyCo (manyTy Γ ks) qs) =
      manyCo (manyTy (retireEnv r Γ) ks) (fun i => (qs i).map (retire r))
    clear as
    induction c with
    | succ c ih => exact congrArg (fun Δ => Env.co Δ _) (ih (fun i => qs i.castSucc))
    | zero =>
      change retireEnv r (manyTy Γ ks) = manyTy (retireEnv r Γ) ks
      clear qs
      induction b with
      | zero => rfl
      | succ b ih => exact congrArg (fun Δ => Env.ty Δ _) (ih (fun i => ks i.castSucc))

theorem retireBranch {s : KDecl ops p b c d} {i} {xs : Fin p → Ty ops n}
    (decl : (globals g).constructors i = some ⟨p,b,c,d,s⟩) :
    retireEnv r (branchEnv Γ s xs) = branchEnv (retireEnv r Γ) s (fun i => retire r (xs i)) := by
  obtain ⟨⟨_,_,_,_,s⟩,_,e⟩ := Option.map_eq_some_iff.mp decl
  cases e
  change retireEnv r (block Γ _ _ _) = block (retireEnv r Γ) _ _ _
  rw [retireBlock]
  have eq : (fun j => retire r (upTy xs b j)) = upTy (fun i => retire r (xs i)) b := by
    funext j
    cases j using Fin.addCases <;> simp only [upTy,joinVec,Fin.addCases_left,
      Fin.addCases_right,retireTyRename] <;> rfl
  unfold upTy at eq
  simp only [Eqn.map,retireSubst,retire_public,eq]

private def Fixed (j : Judgment ops) : Prop :=
  match j with
  | .kind Γ A _ => unused Γ r → retire r A = A
  | _ => True

private theorem fixedCases : IC.Cases (rules g) (rules g) (Fixed r) := by
  refine staticCases ?_ ?_
  · rintro j ⟨a,b⟩ _ ih
    cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
    all_goals intro fresh
    case tyVar => rfl
    case tyApp => rw [retireApp,ih (0 : Fin 2) fresh,ih (1 : Fin 2) fresh]
    case tyConst => exact retireConstant ..
    case tyForall => rw [retireAll,ih (0 : Fin 1) (unusedTy.mpr fresh)]
    case tyFam =>
      rw [retireFamily]; exact congrArg _ (funext fun i => ih (.inr i) fresh)
  · rintro j ⟨a,b⟩ ps ih
    cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
    all_goals intro fresh
    case retiredTy => rfl
    case regionTy =>
      rename_i mem
      exact retireRegion r _ (by rintro rfl; exact fresh _ _ mem)

theorem retireFixed {A k} (a : Holds g (.kind Γ A k)) (fresh : unused Γ r) :
    retire r A = A := (fixedCases (g := g) r).derive a fresh

theorem retireEnvFixed (ok : Holds g (.valid Γ)) (fresh : unused Γ r) : retireEnv r Γ = Γ := by
  induction Γ with
  | empty => rfl
  | ty Γ k ih => rw [retireEnv,ih (Base.validTyInv ok) (unusedTy.mp fresh)]
  | co Γ q ih =>
    have k := Base.validCoInv ok
    obtain ⟨a,b⟩ := Base.kindPropInv k
    rw [retireEnv,ih (validOfKind k) fresh]
    simp only [Eqn.map,retireFixed r a fresh,retireFixed r b fresh]
  | tm Γ A ih =>
    have a := Base.validTmInv ok
    rw [retireEnv,ih (validOfKind a) fresh,retireFixed r a fresh]
  | localDecl Γ a ih =>
    obtain ⟨t,_,ts,rfl⟩ := localStore a
    obtain ⟨_,base,k⟩ := validStoreInv (Γ := Γ) (ts := ts) (r := t) ok
    have ne : t ≠ r := by rintro rfl; exact fresh _ _ List.mem_cons_self
    have old : unused Γ r := fun _ _ m => fresh _ _ (List.mem_cons_of_mem _ m)
    have emp : unused (extendStore Γ t (size := 0) Fin.elim0) r := by
      intro _ _ m
      rcases List.mem_cons.mp m with e|m
      · exact ne (storeInj e).1.symm
      · exact old _ _ m
    change retireEnv r (extendStore Γ t ts) = extendStore Γ t ts
    rw [retireOther r ne,ih base old]
    exact congrArg (extendStore Γ t) (funext fun i => retireFixed r (k i) emp)

end Languages.SystemFC.WithST
