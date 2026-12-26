import Languages.SystemF.Backtranslation.Handler

/-! §8.2. `Layout` assigns a set of admissible old terms to each erased occurrence. Occurrences of
the same address may use different sets. Index `I` includes the outer region's marking
specification and stays fixed until the inner computation returns. No syntax coloring is
needed. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "L" => Untyped.lam
local notation "V" => Untyped.var (E := target)
local notation "sub" => Untyped.subst

abbrev Family (I : Type) (m : Nat) := I → Term m → Prop
abbrev Locations (I : Type) := Nat → Nat → Family I 0 → Prop

variable {I B : Type} {A : Locations I} {D : Locations B} {m k : Nat}

def exactTerm (x : Term m) : Family I m := fun _ y => y = x
def abstracted (P : Family I (m+1)) : Family I m := fun i y => ∃ b, P i b ∧ y = L b
def applied (P Q : Family I m) : Family I m :=
  fun i y => ∃ f x, P i f ∧ Q i x ∧ y = f ◃ x
def raised (P : Family I 0) : Family I m := fun i y => ∃ x, P i x ∧ y = lift m x

inductive Layout (A : Locations I) : ∀ {m}, Term m → Family I m → Prop where
  | var {m : Nat} (i : Fin m) : Layout A (V i) (exactTerm (V i))
  | lam {m : Nat} {b : Term (m+1)} {P} : Layout A b P → Layout A (L b) (abstracted P)
  | app {m : Nat} {x y : Term m} {P Q} :
      Layout A x P → Layout A y Q → Layout A (x ◃ y) (applied P Q)
  | fix {m : Nat} : Layout A (m := m) Fix.erased (exactTerm Fix.erased)
  | prim {m : Nat} (p : ST.Prim) (h : p ≠ .modifySTRef') :
      Layout A (m := m) (op p) (exactTerm (lift m (WithFix.erase (translation p h).val)))
  | loc {m r i : Nat} {P} : A r i P → Layout A (m := m) (loc r i) (raised P)

namespace Layout
variable {x : Term m} {P : Family I m}

theorem of_back {y : Term m} (h : Back translation x y) :
    ∃ P, Layout A x P ∧ ∀ i, P i y := by
  induction h with
  | var i => exact ⟨_,.var i,fun _ => rfl⟩
  | lam _ ih =>
    obtain ⟨_,a,u⟩ := ih
    exact ⟨_,.lam a,fun i => ⟨_,u i,rfl⟩⟩
  | app _ _ ih ix =>
    obtain ⟨_,a,u⟩ := ih
    obtain ⟨_,b,v⟩ := ix
    exact ⟨_,.app a b,fun i => ⟨_,_,u i,v i,rfl⟩⟩
  | fix => exact ⟨_,.fix,fun _ => rfl⟩
  | prim p h => exact ⟨_,.prim p h,fun _ => rfl⟩

/-- Extend a map on individual reference occurrences to entire terms via the relation at the same
index. -/
theorem transport (h : Layout A x P) (R : I → B → Prop)
    (move : ∀ {r i U}, A r i U → ∃ T, D r i T ∧ ∀ {a b y}, R a b → U a y → T b y) :
    ∃ Q, Layout D x Q ∧ ∀ {a b y}, R a b → P a y → Q b y := by
  induction h with
  | var i => exact ⟨_,.var i,fun _ h => h⟩
  | fix => exact ⟨_,.fix,fun _ h => h⟩
  | prim p h => exact ⟨_,.prim p h,fun _ t => t⟩
  | loc a =>
    obtain ⟨_,b,h⟩ := move a
    exact ⟨_,.loc b,fun e ⟨_,u,t⟩ => ⟨_,h e u,t⟩⟩
  | lam _ ih =>
    obtain ⟨_,b,h⟩ := ih
    exact ⟨_,.lam b,fun e ⟨_,u,t⟩ => ⟨_,h e u,t⟩⟩
  | app _ _ ih ix =>
    obtain ⟨_,b,h⟩ := ih
    obtain ⟨_,c,g⟩ := ix
    exact ⟨_,.app b c,fun e ⟨_,_,u,v,t⟩ => ⟨_,_,h e u,g e v,t⟩⟩

theorem mono {D' : Locations I} (h : Layout A x P) (ext : ∀ {r i U}, A r i U → D' r i U)
    : Layout D' x P := by
  induction h with
  | var i => exact .var i
  | fix => exact .fix
  | prim p h => exact .prim p h
  | loc a => exact .loc (ext a)
  | lam _ a => exact .lam a
  | app _ _ a b => exact .app a b

theorem preserve (h : Layout A x P) {a b : I}
    (move : ∀ {r i U}, A r i U → ∀ {y}, U a y → U b y) :
    ∀ {y}, P a y → P b y := by
  induction h with
  | var | fix | prim => exact fun h => h
  | loc a => exact fun ⟨_,u,t⟩ => ⟨_,move a u,t⟩
  | lam _ ih => exact fun ⟨_,u,t⟩ => ⟨_,ih u,t⟩
  | app _ _ ih ix => exact fun ⟨_,_,u,v,t⟩ => ⟨_,_,ih u,ix v,t⟩

private theorem subst_aux (h : Layout A x P)
    (S : ∀ {m k}, (Fin m → Term k) → (I → (Fin m → Term k) → Prop) → Prop)
    (point : ∀ {m k} {σ : Fin m → Term k} {T}, S σ T → ∀ j,
      ∃ Q, Layout A (σ j) Q ∧ ∀ {i τ}, T i τ → Q i (τ j))
    (up : ∀ {m k} {σ : Fin m → Term k} {T}, S σ T →
      ∃ U, S (Untyped.liftSub 1 σ) U ∧ ∀ {i τ}, T i τ → U i (Untyped.liftSub 1 τ))
    {σ : Fin m → Term k} {T} (s : S σ T) :
    ∃ Q, Layout A (sub σ x) Q ∧ ∀ {i τ y}, T i τ → P i y → Q i (sub τ y) := by
  induction h generalizing k with
  | var j =>
    obtain ⟨_,a,b⟩ := point s j
    refine ⟨_,a,?_⟩
    intro i τ y t e; cases e; exact b t
  | fix =>
    rw [sub_fix]; refine ⟨_,.fix,?_⟩
    intro i τ y t e; cases e; exact sub_fix _
  | prim p ok =>
    rw [subst_op]; refine ⟨_,.prim p ok,?_⟩
    intro i τ y t e; cases e; exact sub_lift _ _
  | loc a =>
    rw [subst_loc]; refine ⟨_,.loc a,?_⟩
    rintro i τ _ _ ⟨_,u,rfl⟩; exact ⟨_,u,sub_lift _ _⟩
  | lam _ ih =>
    obtain ⟨_,l,e⟩ := up s
    obtain ⟨_,a,b⟩ := ih l
    rw [Untyped.subst_lam]
    refine ⟨_,.lam a,?_⟩
    rintro i τ _ t ⟨_,u,rfl⟩
    exact ⟨_,b (e t) u,Untyped.subst_lam _ _⟩
  | app _ _ ih ix =>
    obtain ⟨_,a,b⟩ := ih s
    obtain ⟨_,c,d⟩ := ix s
    rw [subst_app]; refine ⟨_,.app a c,?_⟩
    rintro i τ _ t ⟨_,_,u,v,rfl⟩
    exact ⟨_,_,b t u,d t v,subst_app _ _ _⟩

private theorem rename (h : Layout A x P) (ρ : Fin m → Fin k) :
    ∃ Q, Layout A (Untyped.rename ρ x) Q ∧ ∀ {i y}, P i y → Q i (Untyped.rename ρ y) := by
  have eq (a : Term m) : Untyped.rename ρ a = sub (V ∘ ρ) a :=
    (TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (Untyped.rename ρ a)).symm.trans
      (Untyped.subst_rename ρ Untyped.var a)
  let S := fun {m k} (σ : Fin m → Term k) (T : I → (Fin m → Term k) → Prop) =>
    (∀ j, ∃ a, σ j = V a) ∧ ∀ i τ, T i τ → τ = σ
  have point : ∀ {m k} {σ : Fin m → Term k} {T}, S σ T → ∀ j,
      ∃ Q, Layout A (σ j) Q ∧ ∀ {i τ}, T i τ → Q i (τ j) := by
    intro m k σ T s j
    obtain ⟨a,e⟩ := s.1 j
    rw [e]
    exact ⟨_,.var a,fun {i τ} h => congrFun (s.2 i τ h) j |>.trans e⟩
  have up : ∀ {m k} {σ : Fin m → Term k} {T}, S σ T →
      ∃ U, S (Untyped.liftSub 1 σ) U ∧ ∀ {i τ}, T i τ → U i (Untyped.liftSub 1 τ) := by
    intro m k σ T s
    refine ⟨fun _ τ => τ = Untyped.liftSub 1 σ,⟨?_,fun _ _ h => h⟩,
      fun {i τ} h => congrArg _ (s.2 i τ h)⟩
    intro j
    cases j using Fin.lastCases with
    | last => simp only [Untyped.liftSub,addCases_one,snoc_last]; exact ⟨_,rfl⟩
    | cast j =>
      obtain ⟨a,e⟩ := s.1 j
      simp only [Untyped.liftSub,addCases_one,snoc_castSucc,e]
      exact ⟨a.castSucc,rfl⟩
  rw [eq]
  obtain ⟨_,a,b⟩ := h.subst_aux S point up (T := fun _ τ => τ = V ∘ ρ) (σ := V ∘ ρ)
    ⟨fun _ => ⟨_,rfl⟩,fun _ _ h => h⟩
  refine ⟨_,a,?_⟩
  intro i y h; rw [eq]; exact b rfl h

theorem substitute (h : Layout A x P) {σ : Fin m → Term k}
    {T : I → (Fin m → Term k) → Prop}
    (s : ∀ j, ∃ Q, Layout A (σ j) Q ∧ ∀ {i τ}, T i τ → Q i (τ j)) :
    ∃ Q, Layout A (sub σ x) Q ∧ ∀ {i τ y}, T i τ → P i y → Q i (sub τ y) := by
  refine h.subst_aux (fun {_ _} σ T => ∀ j,
    ∃ Q, Layout A (σ j) Q ∧ ∀ {i τ}, T i τ → Q i (τ j)) (fun t => t) ?_ s
  intro m k σ T t
  refine ⟨fun i δ => ∃ τ, T i τ ∧ δ = Untyped.liftSub 1 τ,?_,fun u => ⟨_,u,rfl⟩⟩
  intro j
  cases j using Fin.lastCases with
  | last =>
    simp only [Untyped.liftSub,addCases_one,snoc_last]
    refine ⟨_,.var _,?_⟩
    rintro i _ ⟨_,_,rfl⟩; simp only [Untyped.liftSub,addCases_one,snoc_last]; rfl
  | cast j =>
    obtain ⟨_,a,b⟩ := t j
    simp only [Untyped.liftSub,addCases_one,snoc_castSucc]
    obtain ⟨_,c,d⟩ := a.rename Fin.castSucc
    refine ⟨_,c,?_⟩
    rintro i _ ⟨_,u,rfl⟩
    simp only [Untyped.liftSub,addCases_one,snoc_castSucc]
    exact d (b u)

theorem beta_body {b : Term 1} {U} {a : Expr} {T} (h : Layout A b U) (arg : Layout A a T) :
    ∃ Q, Layout A (sub (fun _ => a) b) Q ∧
      ∀ {i y z}, U i y → T i z → Q i (sub (fun _ => z) y) := by
  obtain ⟨_,q,v⟩ := h.substitute (σ := fun _ => a)
    (T := fun i τ => ∀ j, T i (τ j)) (fun j => ⟨_,arg,fun t => t j⟩)
  exact ⟨_,q,fun u t => v (fun _ => t) u⟩

end Layout
end Languages.SystemF.WithST.NoStrict.Replay
