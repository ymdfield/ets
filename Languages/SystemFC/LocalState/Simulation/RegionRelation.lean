import ExtensibleTypeSystem.Libraries.Fresh
import Languages.SystemFC.LocalState.Erased.Noninterference

/-! Allow closed local computations only on the left. Free variable substitution leaves `skip`
unchanged, and the result refers to no additional regions. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Fresh Term

def weight : Term m → Nat
  | .lam x | .force x | .get x | .run _ _ x | .cases _ _ x _ => weight x + 1
  | .app x y | .seq x y | .set x y => weight x + weight y + 1
  | _ => 1

theorem weight_rename (t : Term m) (ρ : Fin m → Fin n) : weight (t.rename ρ) = weight t := by
  induction t generalizing n <;> simp only [rename,weight, *]

def LocalResult (p y : Expr) :=
  Public y ∧ weight y < weight (.app (.prim .runST) p) ∧
  ∀ n, dyn.Steps .eval (n+1,.run n empty.2 p) (n+1,y)

inductive Rel (W : Names) : Term m → Term m → Prop where
  | var : Rel W (.var i) (.var i)
  | lam : Rel W b c → Rel W (.lam b) (.lam c)
  | delay : Rel W b c → Rel W (.delay b) (.delay c)
  | app : Rel W f g → Rel W x y → Rel W (.app f x) (.app g y)
  | force : Rel W x y → Rel W (.force x) (.force y)
  | data : Rel W (.data k) (.data k)
  | cases {ks : Alternatives z} {d : Fin z → Nat} {a b : ∀ i, Term (m+d i)} :
      Rel W x y → (∀ i, Rel W (a i) (b i)) → Rel W (.cases ks d x a) (.cases ks d y b)
  | prim : Rel W (.prim p) (.prim p)
  | loc : W r s → Rel W (.loc r i) (.loc s i)
  | get : Rel W x y → Rel W (.get x) (.get y)
  | set : Rel W x y → Rel W a b → Rel W (.set x a) (.set y b)
  | seq : Rel W x y → Rel W a b → Rel W (.seq x a) (.seq y b)
  | run {h g : Fin k → Term m} : W r s → (∀ i, Rel W (h i) (g i)) → Rel W x y →
      Rel W (.run r h x) (.run s g y)
  | skip {p y : Expr} : LocalResult p y → Rel W (.app (.prim .runST) (lift m p)) (lift m y)

namespace Rel
variable {W V : Names} {x y : Term m}

theorem refl (p : Public x) : Rel W x x := by
  induction p <;> constructor <;> assumption

theorem mono (h : Rel W x y) (ext : Extends W V) : Rel V x y := by
  induction h
  case skip t => exact .skip t
  all_goals constructor <;> first | assumption | apply ext; assumption

theorem rename (h : Rel W x y) (ρ : Fin m → Fin n) :
    Rel W (x.rename ρ) (y.rename ρ) := by
  induction h generalizing n
  case skip t =>
    rw [Term.rename,Term.rename,rename_lift,rename_lift]
    exact .skip t
  all_goals simp only [Term.rename]; constructor <;> first | assumption | solve_by_elim

theorem subst (h : Rel W x y) {σ τ : Fin m → Term n} (s : ∀ i, Rel W (σ i) (τ i)) :
    Rel W (x.subst σ) (y.subst τ) := by
  have upRel {m n} {σ τ : Fin m → Term n} (s : ∀ i, Rel W (σ i) (τ i)) (d) :
      ∀ i, Rel W (under σ d i) (under τ d i) := by
    intro i
    cases i using Fin.addCases <;> simp only [under,joinVec,Fin.addCases_left,Fin.addCases_right]
    · exact (s _).rename _
    · exact .var
  induction h generalizing n
  case var => exact s _
  case skip t =>
    rw [Term.subst,Term.subst,subst_lift,subst_lift]
    exact .skip t
  case lam _ ih => exact .lam (ih (upRel s _))
  case cases _ _ ih b => exact .cases (ih s) (fun i => b i (upRel s _))
  case run r _ _ ih a => exact .run r (fun i => ih i s) (a s)
  all_goals simp only [Term.subst]; constructor <;> solve_by_elim

end Rel
end Languages.SystemFC.WithST.Erased
