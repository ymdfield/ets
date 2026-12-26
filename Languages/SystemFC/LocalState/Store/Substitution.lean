import Languages.SystemFC.LocalState.Store.Plain
import Languages.SystemFC.Safety.Substitution.Terms

/-! Simultaneous substitution into terms without active heaps. `plain` excludes `run`; `Stores`
supplies `locTy` premises for every target location. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open scoped Base
open Base (renameTm block varHas kindVar coVar substApp substConstant)
variable {g : WithPrelude source} {n u m p v w b c d : Nat} {Γ : Env ops n u m}
  {Δ : Env ops p v w} {e : Tm ops n u m} {A : Ty ops n} {W : World ops}
  {σ : Fin n → Ty ops p} {τ : Fin u → Co ops p v} {θ : Fin m → Tm ops p v w}

section
variable (σ : Fin n → Ty ops p) (τ : Fin u → Co ops p v) (θ : Fin m → Tm ops p v w)
  (s A : Ty ops n) (x y : Tm ops n u m)

theorem substOp (a : Prim) : subst σ τ θ (op a) = op a := by
  unfold subst op Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; cases i

theorem substLoc (r i) : subst σ τ θ (loc r i A) = loc r i (substTy σ A) := by
  unfold subst loc Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; freeSub

theorem substGet : subst σ τ θ (getST s A x) =
    getST (substTy σ s) (substTy σ A) (subst σ τ θ x) := by
  unfold subst getST Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; rcases i with (_|_)|_ <;> freeSub

theorem substSet : subst σ τ θ (setST s A x y) =
    setST (substTy σ s) (substTy σ A) (subst σ τ θ x) (subst σ τ θ y) := by
  unfold subst setST Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; rcases i with (_|_)|(_|_) <;> freeSub

theorem substSeq : subst σ τ θ (Runtime.seq x y) =
    Runtime.seq (subst σ τ θ x) (subst σ τ θ y) := by
  unfold subst Runtime.seq Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; cases i <;> freeSub
end

theorem locHas {r l} {ts : Fin l → Ty ops n} (i : Fin l)
    (mem : storeSig r l ts ∈ Γ.localDecls) (k : Holds g (.kind Γ (ts i) star)) :
    Holds g (.has Γ (loc (.live r) i.val (ts i)) (stref (region (.live r)) (ts i))) :=
  .apply (.inr (.inl ⟨.locTy _ i _ _ _ Γ r ts mem,⟨rfl⟩⟩)) (Fin.cases k (fun j => nomatch j))

theorem getHas {s} (x : Holds g (.has Γ e (stref s A))) :
    Holds g (.has Γ (getST s A e) (st s A)) :=
  .apply (.inr (.inl ⟨.getTy _ _ _ Γ s A e,⟨rfl⟩⟩)) (Fin.cases x (fun j => nomatch j))

theorem setHas {s y} (x : Holds g (.has Γ e (stref s A))) (a : Holds g (.has Γ y A)) :
    Holds g (.has Γ (setST s A e y) (st s (stref s A))) :=
  .apply (.inr (.inl ⟨.setTy _ _ _ Γ s A e y,⟨rfl⟩⟩))
    (Fin.cases x (Fin.cases a (fun j => nomatch j)))

theorem seqHas {B y} (x : Holds g (.has Γ e A)) (a : Holds g (.has Γ y B)) :
    Holds g (.has Γ (Runtime.seq e y) B) :=
  .apply (.inr (.inl ⟨.seqTy _ _ _ Γ e y A B,⟨rfl⟩⟩))
    (Fin.cases x (Fin.cases a (fun j => nomatch j)))

private theorem termMap
    (image : ∀ {n u m}, Env ops n u m → Tm ops n u m → Ty ops n → Prop)
    (useVar : ∀ {n u m} {Γ : Env ops n u m} {e A}, Holds g (.valid Γ) →
      image Γ e A → Holds g (.has Γ e A))
    (wk : ∀ {n u m b c d} {Γ : Env ops n u m} {e A}
      {ks : Fin b → Kind} {qs : Fin c → Eqn ops (n+b)} {as : Fin d → Ty ops (n+b)},
      Holds g (.valid (block Γ ks qs as)) → image Γ e A →
        image (block Γ ks qs as) (renameTm (Fin.castAdd b) (Fin.castAdd c) (Fin.castAdd d) e)
          (renameTy (Fin.castAdd b) A))
    (new : ∀ {n u m} (Γ : Env ops n u m) i, Holds g (.valid Γ) → image Γ (var i) (Γ.terms i))
    (h : Holds g (.has Γ e A)) (plainE : plain W d e) (f : Base.Maps image (rules g) Γ Δ σ τ θ) :
    Holds g (.has Δ (subst σ τ θ e) (substTy σ A)) := by
  suffices cases : IC.Cases (rules g) (rules g) (Base.TermMap image (rules g) (plain W d)) from
    cases.derive h plainE f
  refine staticCases (Base.termMapCases image useVar wk new _ plain_child) ?_
  rintro j ⟨a,b⟩ ps ih
  cases a <;> rcases b with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro safe p v w Δ σ τ θ map
  case runTy => exact False.elim safe
  case primTy =>
    rw [substOp,Base.closedTy]
    exact .apply (.inr (.inl ⟨.primTy _ _ _ Δ _,⟨rfl⟩⟩)) (Fin.cases map.2.1 (fun i => nomatch i))
  case locTy =>
    rename_i i _ _ _ Γ r ts mem
    have inc : Stores Γ Δ σ := map.1
    obtain ⟨_,_,m,le,eq⟩ := inc mem
    have k := kindSubst (ps (0 : Fin 1)) map.2.1 inc.includes map.2.2.1
    simp only [substLoc,stref,bin,substApp,substConstant,substRegion,← eq i] at k ⊢
    exact locHas (i.castLE le) m k
  case retiredLocTy =>
    have k := kindSubst (ps (0 : Fin 1)) map.2.1 (Stores.includes map.1) map.2.2.1
    simp only [substLoc,stref,bin,substApp,substConstant,substRegion]
    exact .apply (.inr (.inl ⟨.retiredLocTy _ _ _ _ _ Δ _,⟨rfl⟩⟩)) (Fin.cases k (fun i => nomatch i))
  case getTy =>
    have t := ih (0 : Fin 1) (plain_scope.mp (safe (.inr ()))) map
    simp only [substGet,st,stref,bin,substApp,substConstant] at t ⊢
    exact getHas t
  case setTy =>
    have t := ih (0 : Fin 2) (plain_scope.mp (safe (.inr true))) map
    simp only [substSet,st,stref,bin,substApp,substConstant] at t ⊢
    exact setHas t (ih (1 : Fin 2) (plain_scope.mp (safe (.inr false))) map)
  case seqTy =>
    rw [substSeq]
    exact seqHas (ih (0 : Fin 2) (plain_scope.mp (safe true)) map)
      (ih (1 : Fin 2) (plain_scope.mp (safe false)) map)

theorem termRename (h : Holds g (.has Γ e A)) (safe : plain W d e) (ok : Holds g (.valid Δ))
    (ρ : Fin n → Fin p) (ι : Fin u → Fin v) (ξ : Fin m → Fin w) (inc : Stores Γ Δ (tvar ∘ ρ))
    (f : ∀ i, Δ.types (ρ i) = Γ.types i)
    (cs : ∀ i, Δ.cos (ι i) = (Γ.cos i).map (renameTy ρ))
    (ts : ∀ i, Δ.terms (ξ i) = renameTy ρ (Γ.terms i)) :
    Holds g (.has Δ (renameTm ρ ι ξ e) (renameTy ρ A)) := by
  rw [Base.renameTmSub,Base.renameAsSubst]
  rw [show renameTy (E := ops) ρ = substTy (tvar ∘ ρ) from funext (Base.renameAsSubst ρ)] at cs ts
  refine termMap (fun Γ e A => ∃ i, e = var i ∧ Γ.terms i = A) ?_ ?_ ?_ h safe
    ⟨inc,ok,?_,?_,fun i => ⟨ξ i,rfl,ts i⟩⟩
  · rintro _ _ _ Γ _ _ ok ⟨i,rfl,rfl⟩; exact varHas ok i
  · rintro _ _ _ _ _ d Γ _ _ ks qs as _ ⟨i,rfl,rfl⟩
    exact ⟨i.castAdd d,rfl,by rw [Base.blockTerms,joinVec,Fin.addCases_left]⟩
  · exact fun _ i _ => ⟨i,rfl,rfl⟩
  · intro i; rw [← f]; exact kindVar ok _
  · intro i
    have a := coVar ok (ι i)
    rw [cs] at a
    exact a

theorem termSubst (h : Holds g (.has Γ e A)) (safe : plain W d e) (ok : Holds g (.valid Δ))
    (inc : Stores Γ Δ σ) (f : ∀ i, Holds g (.kind Δ (σ i) (Γ.types i)))
    (cs : ∀ i, Holds g (.coEq Δ (τ i) (Γ.cos i).r (substTy σ (Γ.cos i).lhs) (substTy σ (Γ.cos i).rhs)))
    (ts : ∀ i, Holds g (.has Δ (θ i) (substTy σ (Γ.terms i))))
    (images : ∀ i, plain W p (θ i)) :
    Holds g (.has Δ (subst σ τ θ e) (substTy σ A)) := by
  refine termMap (fun {n _ _} Γ e A => Holds g (.has Γ e A) ∧ ∃ d ≤ n, plain W d e)
    (fun _ a => a.1) ?_ (fun Γ i ok => ⟨varHas ok i,0,Nat.zero_le _,fun j => nomatch j⟩)
    h safe ⟨inc,ok,f,cs,fun i => ⟨ts i,p,Nat.le_refl _,images i⟩⟩
  rintro n u m b c d Γ e A ks qs as ok ⟨a,j,le,q⟩
  refine ⟨termRename a q ok _ _ _ Stores.weaken ?_ ?_ ?_,j,Nat.le_add_right_of_le le,?_⟩
  · intro i; rw [Base.blockTypes,joinVec,Fin.addCases_left]
  · intro i; rw [Base.blockCos,joinVec,Fin.addCases_left]
  · intro i; rw [Base.blockTerms,joinVec,Fin.addCases_left]
  · exact plain_rename q _ (fun _ => ⟨le,Nat.le_add_right_of_le le⟩) (fun _ _ _ => rfl)

end Languages.SystemFC.WithST
