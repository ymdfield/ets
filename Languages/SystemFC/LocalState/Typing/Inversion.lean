import Languages.SystemFC.LocalState.Typing.Kinding

/-! Invert the final ST rule. In execution judgments extract typing of all cells and the action
under the same store declaration. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
open Base (unScope binInj allInj appInv tappInv castInv)

variable {g : WithPrelude source} {n u m r : Nat} {Γ : Env ops n u m}
  {A B s : Ty ops n} {x y : Tm ops n u m}

local macro "invertST " a:term " at " h:ident " with " e:ident ppSpace ps:ident : tactic =>
  `(tactic| (
    replace $h := extension $h True.intro
    generalize $e : $a = term at *
    obtain ⟨⟨r,s⟩,$ps:ident⟩ := $h
    cases r <;> rcases s with ⟨eq⟩ <;> cases eq <;> try cases (Tree.node.inj $e).1))

theorem primInv {p} (h : Holds g (.has Γ (ST.op p) A)) :
    A = renameTy Fin.elim0 (scheme p) ∧ Holds g (.valid Γ) := by
  invertST (ST.op p : Tm ops n u m) at h with e ps
  exact ⟨rfl,ps (0 : Fin 1)⟩

theorem locInv {ρ i} (h : Holds g (.has Γ (loc ρ i A) B)) :
    B = stref (region ρ) A ∧ Holds g (.kind Γ A star) ∧
    ∀ r, ρ = .live r → ∃ size, ∃ (ts : Fin size → Ty ops n) (j : Fin size),
      storeSig r size ts ∈ Γ.localDecls ∧ i = j.val ∧ A = ts j := by
  invertST (loc ρ i A) at h with e ps
  all_goals
    cases unScope (congrFun (eq_of_heq (Tree.node.inj e).2) ())
    refine ⟨rfl,ps (0 : Fin 1),?_⟩
  · rename_i size i r ts mem
    intro _ eq
    cases eq
    exact ⟨size,ts,i,mem,rfl,rfl⟩
  · intro r eq; cases eq

theorem getInv (h : Holds g (.has Γ (getST s A x) B)) :
    B = st s A ∧ Holds g (.has Γ x (stref s A)) := by
  invertST (getST s A x) at h with e ps
  have cs := eq_of_heq (Tree.node.inj e).2
  cases unScope (congrFun cs (.inl true))
  cases unScope (congrFun cs (.inl false))
  cases unScope (congrFun cs (.inr ()))
  exact ⟨rfl,ps (0 : Fin 1)⟩

theorem setInv (h : Holds g (.has Γ (setST s A x y) B)) :
    B = st s (stref s A) ∧ Holds g (.has Γ x (stref s A)) ∧ Holds g (.has Γ y A) := by
  invertST (setST s A x y) at h with e ps
  have cs := eq_of_heq (Tree.node.inj e).2
  cases unScope (congrFun cs (.inl true))
  cases unScope (congrFun cs (.inl false))
  cases unScope (congrFun cs (.inr true))
  cases unScope (congrFun cs (.inr false))
  exact ⟨rfl,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem seqInv (h : Holds g (.has Γ (Runtime.seq x y) B)) :
    (∃ A, Holds g (.has Γ x A)) ∧ Holds g (.has Γ y B) := by
  invertST (Runtime.seq x y) at h with e ps
  have cs := eq_of_heq (Tree.node.inj e).2
  cases unScope (congrFun cs true)
  cases unScope (congrFun cs false)
  exact ⟨⟨_,ps (0 : Fin 2)⟩,ps (1 : Fin 2)⟩

variable {z : State ops n u m}

theorem runInv (h : Holds g (.has Γ (closeRun r z) A)) :
    Holds g (.extra Γ (configGoal r z) A) ∧ Holds g (.kind Γ A star) := by
  invertST (closeRun r z) at h with e ps
  have cs := eq_of_heq (Tree.node.inj e).2
  cases funext (fun i => unScope (congrFun cs (.inl i)))
  cases funext (fun i => unScope (congrFun cs (.inr (.inl i))))
  cases unScope (congrFun cs (.inr (.inr ())))
  exact ⟨ps (0 : Fin 2),ps (1 : Fin 2)⟩

def HeapTyped (g : WithPrelude source) (Γ : Env ops n u m) (r : Nat) (h : Heap ops n u m) :=
  unused Γ r ∧ Holds g (.valid (extendStore Γ r h.2.1)) ∧
    ∀ i, Holds g (.has (extendStore Γ r h.2.1) (h.2.2 i) (h.2.1 i))

theorem execInv (h : Holds g (.extra Γ (configGoal r z) A)) :
    HeapTyped g Γ r z.1 ∧ Holds g (.has (extendStore Γ r z.1.2.1) z.2 (st (region (.live r)) A)) := by
  invertST (configGoal r z) at h with e ps
  have cs := eq_of_heq (Tree.node.inj e).2
  cases funext (fun i => unScope (congrFun cs (.inl i)))
  cases funext (fun i => unScope (congrFun cs (.inr (.inl i))))
  cases unScope (congrFun cs (.inr (.inr ())))
  have action := ps (.inl (0 : Fin 1))
  exact ⟨⟨by assumption, validOfHas action,fun i => ps (.inr i)⟩,action⟩

end Languages.SystemFC.WithST
