import ExtensibleTypeSystem.Libraries.Scoped

/-!
Specify the variable sorts visible to each category. For example, types see only type
variables, equality evidence also sees evidence variables, and terms additionally see term
variables. Even categories without variables may have children.
-/
namespace ETS.Binding

/-- `sees s v` means that variables of sort `v` may occur in syntax of category `s`. `self`
ensures that a variable itself is valid syntax; `trans` ensures that syntax substituted for it
is in scope. -/
structure Visibility (C : Type) where
  sees : C → C → Prop
  self : ∀ {s v}, sees s v → sees v v
  trans : ∀ {s v u}, sees s v → sees v u → sees s u

namespace Visibility
variable {C : Type} (V : Visibility C)

abbrev Scope (s : C) := ∀ v, V.sees s v → Nat

/-- A child position may restrict visible sorts and bind any number of variables of each sort. -/
structure Slot (s : C) where
  child : C
  bind : V.Scope child
  subset : ∀ v, V.sees child v → V.sees s v

abbrev scopes : Scopes C where
  Scope := V.Scope
  Var s γ := Σ h : PLift (V.sees s s), Fin (γ s h.down)
  Slot := V.Slot
  target q := q.child
  down q γ := fun v h => γ v (q.subset v h) + q.bind v h

variable (A : Signature V.scopes) {s t : C} {γ δ θ : V.Scope s}

abbrev restrict (γ : V.Scope s) (h : V.sees s t) : V.Scope t := fun u p => γ u (V.trans h p)

abbrev Ren : Signature.Env V.scopes :=
  fun _ x y => ∀ v h, Fin (x v h) → Fin (y v h)

abbrev Sub : Signature.Env V.scopes :=
  fun _ x y => ∀ v h, Fin (x v h) → A.Term v (V.restrict y h)

def ren : A.Action V.Ren where
  image f x := A.var ⟨x.1, f _ x.1.down x.2⟩
  lift := fun {_ _ δ} q f v h => Fin.addCases
    (fun i => Fin.castAdd (q.bind v h) (f v (q.subset v h) i))
    (Fin.natAdd (δ v (q.subset v h)))

abbrev rename (f : V.Ren s γ δ) := (V.ren A).run f

/-- Weaken the images of existing variables by the child's binder counts and map new variables to
the trailing variables. -/
def sub : A.Action (V.Sub A) where
  image f x := f _ x.1.down x.2
  lift := fun {_ _ δ} q f v h => Fin.addCases
    (fun i => V.rename A (fun u p => Fin.castAdd (q.bind u (V.trans h p))) (f v (q.subset v h) i))
    (fun j => A.var ⟨⟨V.self h⟩, Fin.natAdd (δ v (q.subset v h)) j⟩)

abbrev subst (f : V.Sub A s γ δ) := (V.sub A).run f

def idRen (s γ) : V.Ren s γ γ := fun _ _ => id
def idSub (s γ) : V.Sub A s γ γ := fun _ h i => A.var ⟨⟨V.self h⟩, i⟩

def rr (f : V.Ren s γ δ) (g : V.Ren s δ θ) : V.Ren s γ θ := fun v h i => g v h (f v h i)
def sr (f : V.Ren s γ δ) (g : V.Sub A s δ θ) : V.Sub A s γ θ := fun v h i => g v h (f v h i)
def rs (f : V.Sub A s γ δ) (g : V.Ren s δ θ) : V.Sub A s γ θ :=
  fun v h i => V.rename A (fun u p => g u (V.trans h p)) (f v h i)
def ss (f : V.Sub A s γ δ) (g : V.Sub A s δ θ) : V.Sub A s γ θ :=
  fun v h i => V.subst A (fun u p => g u (V.trans h p)) (f v h i)

theorem rename_var (f : V.Ren s γ δ) (x : V.scopes.Var s γ) :
    V.rename A f (A.var (γ := γ) x) = A.var ⟨x.1, f _ x.1.down x.2⟩ := rfl

theorem subst_var (f : V.Sub A s γ δ) (x : V.scopes.Var s γ) :
    V.subst A f (A.var (γ := γ) x) = f _ x.1.down x.2 := rfl

local macro "split_slot" : tactic => `(tactic| (intros; funext v h i; cases i using Fin.addCases))

theorem rename_id (t : A.Term s γ) : V.rename A (V.idRen s γ) t = t := by
  refine (V.ren A).identity V.idRen (by intros; rfl) ?_ t
  split_slot <;> simp only [scopes, ren, idRen, Fin.addCases_left, Fin.addCases_right, id_eq]

theorem subst_id (t : A.Term s γ) : V.subst A (V.idSub A s γ) t = t := by
  refine (V.sub A).identity (V.idSub A) (by intros; rfl) ?_ t
  split_slot <;> simp only [scopes, sub, idSub, Fin.addCases_left, Fin.addCases_right] <;> rfl

theorem rename_rename (f : V.Ren s γ δ) (g : V.Ren s δ θ) (t : A.Term s γ) :
    V.rename A g (V.rename A f t) = V.rename A (V.rr f g) t := by
  refine (V.ren A).compose (V.ren A) (V.ren A) V.rr (by intros; rfl) ?_ f g t
  split_slot <;> simp only [scopes, ren, rr, Fin.addCases_left, Fin.addCases_right]

theorem subst_rename (f : V.Ren s γ δ) (g : V.Sub A s δ θ) (t : A.Term s γ) :
    V.subst A g (V.rename A f t) = V.subst A (V.sr A f g) t := by
  refine (V.ren A).compose (V.sub A) (V.sub A) (V.sr A) (by intros; rfl) ?_ f g t
  split_slot <;> simp only [scopes, ren, sub, sr, Fin.addCases_left, Fin.addCases_right]

theorem rename_subst (f : V.Sub A s γ δ) (g : V.Ren s δ θ) (t : A.Term s γ) :
    V.rename A g (V.subst A f t) = V.subst A (V.rs A f g) t := by
  refine (V.sub A).compose (V.ren A) (V.sub A) (V.rs A) (by intros; rfl) ?_ f g t
  split_slot <;> simp only [scopes, ren, sub, rs, Fin.addCases_left, Fin.addCases_right]
  · erw [rename_rename V, rename_rename V]
    unfold rr
    congr 1
    funext u p i
    exact Fin.addCases_left _
  · erw [rename_var V]; simp only [Fin.addCases_right]

theorem subst_subst (f : V.Sub A s γ δ) (g : V.Sub A s δ θ) (t : A.Term s γ) :
    V.subst A g (V.subst A f t) = V.subst A (V.ss A f g) t := by
  refine (V.sub A).compose (V.sub A) (V.sub A) (V.ss A) (by intros; rfl) ?_ f g t
  split_slot <;> simp only [scopes, sub, ss, Fin.addCases_left, Fin.addCases_right]
  · erw [subst_rename V, rename_subst V]
    unfold sr rs
    congr 1
    funext u p i
    exact Fin.addCases_left _
  · erw [subst_var V]; simp only [Fin.addCases_right]
end Visibility
end ETS.Binding
