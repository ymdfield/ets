import ExtensibleTypeSystem.Libraries.Scoped
import ExtensibleTypeSystem.Libraries.Binding

/-!
Types contain only type variables; terms may contain type and term variables. `V` is the set
of type variable sorts: `Empty` for no type variables, `Unit` for one sort. Child positions
specify whether a type or term is required and how many variables of each sort are introduced
there.
-/
namespace ETS.Binding.TwoLevel
inductive Cat where | ty | tm
open Cat

abbrev Counts (V : Type) := V → Nat
inductive Slot (V : Type) : Cat → Type where
  | type {s} (k : Counts V) : Slot V s
  | term (k : Counts V) (l : Nat) : Slot V tm

abbrev scope (V : Type) : Cat → Type
  | ty => Counts V
  | tm => Counts V × Nat

abbrev scopes (V : Type) : Scopes Cat where
  Scope := scope V
  Var
    | ty, n => Σ v, Fin (n v)
    | tm, nm => Fin nm.2
  Slot := Slot V
  target := fun {s} p => match s, p with
    | _, .type _ => ty
    | _, .term .. => tm
  down := fun {s} p γ => match s, p, γ with
    | ty, .type k, n => extend n k
    | tm, .type k, nm => extend nm.1 k
    | tm, .term k l, nm => (extend nm.1 k, nm.2 + l)

variable {V : Type} (A : Signature (scopes V))
abbrev Ty (n : Counts V) := A.Term ty n
abbrev Tm (n : Counts V) (m : Nat) := A.Term tm (n,m)
variable {n : Counts V} {m : Nat}
def tvar (v : V) (i : Fin (n v)) : Ty A n := A.var ⟨v,i⟩
def var (i : Fin m) : Tm A n m := A.var i

abbrev Ren : Signature.Env (scopes V)
  | ty, n, p => Binding.Ren n p
  | tm, nm, pk => Binding.Ren nm.1 pk.1 × (Fin nm.2 → Fin pk.2)

abbrev Images (n p : Counts V) := ∀ v, Fin (n v) → Ty A p

abbrev Sub : Signature.Env (scopes V)
  | ty, n, p => Images A n p
  | tm, nm, pk => Images A nm.1 pk.1 × (Fin nm.2 → Tm A pk.1 pk.2)

def ren : A.Action Ren where
  image := fun {s γ δ} f x => match s, γ, δ, f, x with
    | ty, _, _, f, x => tvar A x.1 (f x.1 x.2)
    | tm, _, _, f, x => var A (f.2 x)
  lift := fun {s γ δ} p f => match s, γ, δ, p, f with
    | ty, _, _, .type k, f => liftRen f k
    | tm, _, _, .type k, f => liftRen f.1 k
    | tm, _, d, .term k l, f =>
      (liftRen f.1 k, Fin.addCases (fun i => Fin.castAdd l (f.2 i)) (Fin.natAdd d.2))

abbrev rename {s γ δ} (r : Ren (V := V) s γ δ) := (ren A).run r

def up {n p : Counts V} (k : Counts V) (f : Images A n p) : Images A (extend n k) (extend p k) :=
  fun v => Fin.addCases (fun i => rename A (fun u => Fin.castAdd (k u)) (f v i))
    (fun j => tvar A v (Fin.natAdd (p v) j))

def sub : A.Action (Sub A) where
  image := fun {s γ δ} f x => match s, γ, δ, f, x with
    | ty, _, _, f, x => f x.1 x.2
    | tm, _, _, f, x => f.2 x
  lift := fun {s γ δ} p f => match s, γ, δ, p, f with
    | ty, _, _, .type k, f => up A k f
    | tm, _, _, .type k, f => up A k f.1
    | tm, _, d, .term k l, f =>
      (up A k f.1, Fin.addCases
        (fun i => rename A ((fun u => Fin.castAdd (k u)), Fin.castAdd l) (f.2 i))
        (fun j => var A (Fin.natAdd d.2 j)))

abbrev subst {s γ δ} (r : Sub A s γ δ) := (sub A).run r

def idRen : ∀ s γ, Ren (V := V) s γ γ
  | ty, _ => fun _ => id
  | tm, _ => (fun _ => id, id)

def idSub : ∀ s γ, Sub A s γ γ
  | ty, _ => tvar A
  | tm, _ => (tvar A, var A)

def rr : ∀ {s γ δ θ}, Ren (V := V) s γ δ → Ren s δ θ → Ren s γ θ
  | ty, _, _, _, f, g => fun v i => g v (f v i)
  | tm, _, _, _, f, g => (fun v i => g.1 v (f.1 v i), fun i => g.2 (f.2 i))

def sr : ∀ {s γ δ θ}, Ren s γ δ → Sub A s δ θ → Sub A s γ θ
  | ty, _, _, _, f, g => fun v i => g v (f v i)
  | tm, _, _, _, f, g => (fun v i => g.1 v (f.1 v i), fun i => g.2 (f.2 i))

def rs : ∀ {s γ δ θ}, Sub A s γ δ → Ren s δ θ → Sub A s γ θ
  | ty, _, _, _, f, g => fun v i => rename A g (f v i)
  | tm, _, _, _, f, g => (fun v i => rename A g.1 (f.1 v i), fun i => rename A g (f.2 i))

def ss : ∀ {s γ δ θ}, Sub A s γ δ → Sub A s δ θ → Sub A s γ θ
  | ty, _, _, _, f, g => fun v i => subst A g (f v i)
  | tm, _, _, _, f, g => (fun v i => subst A g.1 (f.1 v i), fun i => subst A g (f.2 i))

variable {s : Cat} {γ δ θ : scope V s}

@[simp] theorem rename_tvar {p} (r : Binding.Ren n p) v i :
    rename A (s := ty) (γ := n) (δ := p) r (tvar A (n := n) v i) = tvar A (n := p) v (r v i) := rfl
@[simp] theorem rename_var {a b : Counts V × Nat} (r : Ren tm a b) (i : Fin a.2) :
    rename A (s := tm) (γ := a) (δ := b) r (var A i) = var A (r.2 i) := rfl
@[simp] theorem subst_tvar {p} (r : Images A n p) v i :
    subst A (s := ty) (γ := n) (δ := p) r (tvar A (n := n) v i) = r v i := rfl
@[simp] theorem subst_var {a b : Counts V × Nat} (r : Sub A tm a b) (i : Fin a.2) :
    subst A (s := tm) (γ := a) (δ := b) r (var A i) = r.2 i := rfl

local macro "split_slot" : tactic => `(tactic| (
  first | (apply Prod.ext <;> (first | funext v i | funext i) <;> cases i using Fin.addCases)
        | (funext v i; cases i using Fin.addCases)))

theorem rename_id (t : A.Term s γ) : rename A (idRen s γ) t = t := by
  apply (ren A).identity idRen _ _ t
  · intro s γ x; cases s <;> rfl
  · intro s γ p; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, ren, idRen, liftRen, Fin.addCases_left, Fin.addCases_right, id_eq]

theorem subst_id (t : A.Term s γ) : subst A (idSub A s γ) t = t := by
  apply (sub A).identity (idSub A) _ _ t
  · intro s γ x; cases s <;> rfl
  · intro s γ p; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, sub, idSub, up, Fin.addCases_left, Fin.addCases_right, rename_tvar, rename_var]

theorem rename_rename (f : Ren s γ δ) (g : Ren s δ θ) (t : A.Term s γ) :
    rename A g (rename A f t) = rename A (rr f g) t := by
  refine (ren A).compose (ren A) (ren A) rr ?_ ?_ f g t
  · intro s γ δ θ f g x; cases s <;> rfl
  · intro s γ δ θ p f g; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, ren, rr, liftRen, Fin.addCases_left, Fin.addCases_right]

theorem subst_rename (f : Ren s γ δ) (g : Sub A s δ θ) (t : A.Term s γ) :
    subst A g (rename A f t) = subst A (sr A f g) t := by
  refine (ren A).compose (sub A) (sub A) (sr A) ?_ ?_ f g t
  · intro s γ δ θ f g x; cases s <;> rfl
  · intro s γ δ θ p f g; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, ren, sub, sr, up, liftRen, Fin.addCases_left, Fin.addCases_right]

theorem rename_subst (f : Sub A s γ δ) (g : Ren s δ θ) (t : A.Term s γ) :
    rename A g (subst A f t) = subst A (rs A f g) t := by
  refine (sub A).compose (ren A) (sub A) (rs A) ?_ ?_ f g t
  · intro s γ δ θ f g x; cases s <;> rfl
  · intro s γ δ θ p f g; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, ren, sub, rs, up, liftRen, Fin.addCases_left, Fin.addCases_right,
        rename_tvar, rename_var, rename_rename, rr]

theorem subst_subst (f : Sub A s γ δ) (g : Sub A s δ θ) (t : A.Term s γ) :
    subst A g (subst A f t) = subst A (ss A f g) t := by
  refine (sub A).compose (sub A) (sub A) (ss A) ?_ ?_ f g t
  · intro s γ δ θ f g x; cases s <;> rfl
  · intro s γ δ θ p f g; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, sub, ss, up, Fin.addCases_left, Fin.addCases_right,
        subst_tvar, subst_var, subst_rename, rename_subst, sr, rs]

section
variable {F G : Signature (scopes V)} (R : Signature (scopes V))

theorem extendRight_rename (f : Ren s γ δ) (t : (F ⊕ₛ G).Term s γ) :
    Signature.extendRight R (rename _ f t) = rename _ f (Signature.extendRight R t) := by
  refine Signature.Action.extendRight R (ren _) (ren _) (fun f => f) ?_ ?_ f t
  · intro s γ δ f x; cases s <;> simp only [ren, tvar, var, Signature.extendRight_var]
  · intro s γ δ p f; cases s <;> cases p <;> rfl

def extendSub : ∀ {s γ δ}, Sub (F ⊕ₛ G) s γ δ → Sub (F ⊕ₛ G ⊕ₛ R) s γ δ
  | ty, _, _, f => fun v i => Signature.extendRight R (f v i)
  | tm, _, _, f => (fun v i => Signature.extendRight R (f.1 v i),
                    fun i => Signature.extendRight R (f.2 i))

theorem extendRight_subst (f : Sub (F ⊕ₛ G) s γ δ) (t : (F ⊕ₛ G).Term s γ) :
    Signature.extendRight R (subst _ f t) =
      subst _ (extendSub R f) (Signature.extendRight R t) := by
  refine Signature.Action.extendRight R (sub _) (sub _) (extendSub R) ?_ ?_ f t
  · intro s γ δ f x; cases s <;> rfl
  · intro s γ δ p f; cases s <;> cases p <;> split_slot <;>
      simp only [scopes, sub, extendSub, up, Fin.addCases_left, Fin.addCases_right, extendRight_rename,
        tvar, var, Signature.extendRight_var]
end

/- Use the original environment unchanged at positions without binders. -/
theorem addCases_zero {α : Type} (f : Fin m → α) (g : Fin 0 → α) :
    Fin.addCases (motive := fun _ => α) f g = f := by
  funext i
  exact Fin.addCases_left (m := m) (n := 0) (motive := fun _ => α) (left := f) (right := g) i

theorem lift_zero {p} (f : Binding.Ren n p) : liftRen f (fun _ => 0) = f := by
  funext v
  exact addCases_zero (f v) (Fin.natAdd (p v))

theorem up_zero {p} (f : Images A n p) : up A (fun _ => 0) f = f := by
  funext v
  unfold up
  rw [addCases_zero]
  exact funext fun i => rename_id A (f v i)

theorem lift_ren_term_zero {a b : Counts V × Nat} (f : Ren tm a b) :
    (ren A).lift (.term (fun _ => 0) 0) f = f :=
  Prod.ext (lift_zero f.1) (addCases_zero f.2 (Fin.natAdd b.2))

theorem lift_term_zero {a b : Counts V × Nat} (f : Sub A tm a b) :
    (sub A).lift (.term (fun _ => 0) 0) f = f := by
  apply Prod.ext
  · exact up_zero A f.1
  · dsimp only [sub]
    rw [addCases_zero]
    exact funext fun i => rename_id A (f.2 i)

/-- Prove equations for environment operations on constructors one child position at a time. -/
scoped macro "map_children " ops:ident : tactic => `(tactic| (
  erw [Signature.Action.run_node]
  congr 1
  all_goals
    funext i
    cases i <;> first
      | rfl
      | (erw [lift_term_zero]; rfl)
      | (dsimp only [$ops:ident, Signature.sum, Sum.elim, cond, ren, sub]
         (first | erw [up_zero] | simp only [lift_zero, addCases_zero]) <;>
           first | rfl | exact rename_id _ _ | exact subst_id _ _)))

end ETS.Binding.TwoLevel
