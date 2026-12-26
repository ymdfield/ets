import Languages.SystemFC.LocalState.Store.Evidence
import Languages.SystemFC.Safety.Substitution.Telescope

/-! Simultaneous substitution including stores. Preserve even empty regions. At every existing
address require the target cell type to equal the substitution applied to the original cell
type. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (block manyTy manyCo upTy)

variable {n u m p v w b c d l r : Nat} {Γ : Env ops n u m} {Δ : Env ops p v w}
  {σ : Fin n → Ty ops p} {ks : Fin b → Kind} {qs : Fin c → Eqn ops (n+b)}
  {as : Fin d → Ty ops (n+b)} {ts : Fin l → Ty ops n}

def Stores (Γ : Env ops n u m) (Δ : Env ops p v w) (σ : Fin n → Ty ops p) : Prop :=
  ∀ {r l} {ts : Fin l → Ty ops n}, storeSig r l ts ∈ Γ.localDecls →
    ∃ j, ∃ us : Fin j → Ty ops p, storeSig r j us ∈ Δ.localDecls ∧
      ∃ h : l ≤ j, ∀ i, us (i.castLE h) = substTy σ (ts i)

theorem Stores.includes (h : Stores Γ Δ σ) : Includes Γ Δ := by
  intro r fresh l ts mem
  obtain ⟨_,_,m,_⟩ := h mem
  exact fresh _ _ m

theorem storeBlock {us : Fin l → Ty ops (n+b)} :
    storeSig r l us ∈ (block Γ ks qs as).localDecls ↔
      ∃ ts, storeSig r l ts ∈ Γ.localDecls ∧ us = fun i => renameTy (Fin.castAdd b) (ts i) := by
  induction d with
  | succ d ih => exact ih (as := fun i => as i.castSucc)
  | zero =>
    induction c with
    | succ c ih => exact ih (qs := fun i => qs i.castSucc)
    | zero =>
      change storeSig r l us ∈ (manyTy Γ ks).localDecls ↔ _
      clear qs as
      induction b with
      | zero =>
        change storeSig r l us ∈ Γ.localDecls ↔
          ∃ ts, storeSig r l ts ∈ Γ.localDecls ∧ us = fun i => renameTy id (ts i)
        simp [Base.renameId]
      | succ b ih =>
        unfold manyTy at *
        rw [extendMany,storeTy]
        constructor
        · rintro ⟨xs,mem,rfl⟩
          obtain ⟨ys,m,rfl⟩ := ih.mp mem
          exact ⟨ys,m,by simp only [Base.renameTwice]; rfl⟩
        · rintro ⟨ys,m,rfl⟩
          exact ⟨_,ih.mpr ⟨ys,m,rfl⟩,by simp only [Base.renameTwice]; rfl⟩

theorem Stores.blockMap {qs' : Fin c → Eqn ops (p+b)} {as' : Fin d → Ty ops (p+b)}
    (h : Stores Γ Δ σ) : Stores (block Γ ks qs as) (block Δ ks qs' as') (upTy σ b) := by
  intro r l xs mem
  obtain ⟨ts,m,rfl⟩ := storeBlock.mp mem
  obtain ⟨j,us,m,lt,eq⟩ := h m
  refine ⟨j,_,storeBlock.mpr ⟨us,m,rfl⟩,lt,?_⟩
  intro i; rw [eq,Base.upManyWeak]

instance {g : WithPrelude source} : Base.SubstRules (rules g) where
  stores := Stores
  lift := Stores.blockMap
  kind := fun h => fun a b t ok f => kindSubst t ok
    (fun r fresh => includesOfSupports a r (h.includes r (includesOfSupports b r fresh))) f
  co := fun h t ok f cs => coSubst t ok h.includes f cs
  valid := validOfHas
  coRename := fun h ok inc => coRename h ok (includesOfSupports inc)

theorem Stores.weaken : Stores Γ (block Γ ks qs as) (tvar ∘ Fin.castAdd b) := by
  intro r l xs m
  exact ⟨l,_,storeBlock.mpr ⟨xs,m,rfl⟩,Nat.le_refl _,fun i => Base.renameAsSubst _ _⟩

theorem Stores.add : Stores Γ (extendStore Γ r ts) tvar := by
  intro _ j ys mem
  exact ⟨j,ys,List.mem_cons_of_mem _ mem,Nat.le_refl _,fun i => (Base.substId (ys i)).symm⟩

theorem Stores.allocate {A} : Stores (extendStore Γ r ts) (extendStore Γ r (snoc ts A)) tvar := by
  intro s j ys mem
  rcases List.mem_cons.mp mem with eq|mem
  · obtain ⟨rfl,p⟩ := storeInj eq
    cases p
    refine ⟨_,_,List.mem_cons_self,Nat.le_succ _,?_⟩
    intro i
    rw [Base.substId]
    exact snoc_castSucc _ _ i
  · exact Stores.add mem

end Languages.SystemFC.WithST
