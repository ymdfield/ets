import Languages.SystemF.Observation.Context

/-! Local computations expressed using public operations. Intermediate stores use exactly the
`Heap` of the erased evaluation rules. Writes convert the result of internal `setST` to `()`. -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding Languages.SystemF.ST
namespace Public
variable {n m : Nat} {Γ : Env source n m} {x f : Tm source n m} {s A B : Ty source n}
local notation "Σ₀" => (SystemF.ops ⊕ₛ source)

theorem subST {p} (σ : Fin p → Ty source n) (s A : Ty source p) :
    substTy σ (st s A) = st (substTy σ s) (substTy σ A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.subst Σ₀ (s := .ty)
    (γ := fun _ => p) (δ := fun _ => n) g _) (TwoLevel.up_zero Σ₀ (fun _ => σ))

theorem subRef {p} (σ : Fin p → Ty source n) (s A : Ty source p) :
    substTy σ (stref s A) = stref (substTy σ s) (substTy σ A) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact congrArg (fun g => TwoLevel.subst Σ₀ (s := .ty)
    (γ := fun _ => p) (δ := fun _ => n) g _) (TwoLevel.up_zero Σ₀ (fun _ => σ))

theorem subUnit {p} (σ : Fin p → Ty source n) : substTy σ unitTy = unitTy := by
  apply congrArg (Tree.node _); funext i; cases i

theorem prim (Γ : Env source n m) (a : Prim) :
    publicParts.Has Γ (ST.op a) (substTy (fun i => tvar (Fin.elim0 i)) (scheme a)) := by
  rw [← publicParts.subst_rename Fin.elim0 tvar,publicParts.subst_id]
  exact .apply (.inr (.inr ⟨n,m,Γ,a,⟨rfl⟩⟩)) (fun i => nomatch i)

theorem bind (t : publicParts.Has Γ x (st s A)) (u : publicParts.Has Γ f (arr A (st s B))) :
    publicParts.Has Γ (ST.bindM s A B x f) (st s B) := by
  have c := prim Γ .bind
  rw [scheme] at c
  have b := publicParts.specialize (publicParts.specialize (publicParts.specialize c s) A) B
  simp only [publicParts.subst_arr,subST] at b
  exact publicParts.appTy (publicParts.appTy b t) u

theorem new (s : Ty source n) (t : publicParts.Has Γ x A) :
    publicParts.Has Γ (ST.newSTRef s A x) (st s (stref s A)) := by
  have c := prim Γ .newSTRef
  rw [scheme] at c
  have b := publicParts.specialize (publicParts.specialize c A) s
  rw [publicParts.subst_arr,subST,subRef] at b
  exact publicParts.appTy b t

theorem run {body}
    (t : publicParts.Has (publicParts.weaken Γ) body (st (tvar (Fin.last n)) (renameTy Fin.castSucc A))) :
    publicParts.Has Γ (runST A (tabs body)) A := by
  have c := prim Γ .runST
  rw [scheme] at c
  have g := publicParts.specialize c A
  rw [publicParts.subst_arr,publicParts.subst_all,subST] at g
  exact publicParts.appTy g (publicParts.tabsTy t)

end Public

namespace Local
open Erased
local notation "ap" => Untyped.app
local notation "Steps" => WithST.dyn.Steps
local notation "Step" => WithST.dyn.Step

theorem beta (n) (b : Erased.Term 1) (x : Expr) :
    Step .eval (n,ap (Untyped.lam b) x) (n,Untyped.subst (fun _ => x) b) :=
  .root (.inl (.embed (i := ()) (.inl (.beta n b x))))

theorem ordinary {n m x y} (r) (h : Heap 0) (s : Step .eval (n,x) (m,y)) :
    Step (.exec r) (n,h,x) (m,h,y) :=
  .under (D := WithST.dyn) (i := .eval) (.inr (.ordinary r h)) s

theorem bindFirst {r n m h k x y} (f) (s : Step (.exec r) (n,h,x) (m,k,y)) :
    Step (.exec r) (n,h,Erased.bindM x f) (m,k,Erased.bindM y f) :=
  .under (D := WithST.dyn) (i := .exec r) (.inr (.underBind r f)) s

abbrev empty : Heap 0 := ⟨0,Fin.elim0⟩
abbrev cell (x : Expr) : Heap 0 := ⟨1,snoc Fin.elim0 x⟩

theorem allocate (n r) (x : Expr) (b : Erased.Term 1) :
    Steps (.exec r) (n,empty,Erased.bindM (Erased.newSTRef x) (Untyped.lam b))
      (n,cell x,Untyped.subst (fun _ => loc r 0) b) :=
  .cons (bindFirst _ (.root (.inr (.newRef n r empty x))))
    (.cons (.root (.inr (.bindPure n r (cell x) _ _)))
      (.cons (ordinary _ _ (beta _ _ _)) .refl))

theorem read (n r) (h : Heap 0) (i : Fin h.1) :
    Steps (.exec r) (n,h,Erased.readSTRef (loc r i)) (n,h,Erased.ret (h.2 i)) :=
  .cons (ordinary _ _ (.root (.inr (.read n r i)))) (.cons (.root (.inr (.get n r h i r))) .refl)

theorem write (n r) (x y : Expr) :
    Steps (.exec r) (n,cell x,Erased.writeSTRef (loc r 0) y)
      (n,cell y,Erased.ret (Erased.op .unitVal)) := by
  have overwrite : (⟨1,fun j => if j = (0 : Fin 1) then y else (cell x).2 j⟩ : Heap 0) =
      cell y := by
    apply congrArg (Sigma.mk 1)
    funext i; cases Subsingleton.elim i 0; rfl
  refine .cons (ordinary _ _ (.root (.inr (.write n r 0 y))))
    (.cons (bindFirst _ (.root (.inr (.set n r (cell x) 0 r y)))) ?_)
  erw [overwrite]
  refine .cons (.root (.inr (.bindPure _ _ _ _ _))) (.cons (ordinary _ _ (beta _ _ _)) ?_)
  rw [subst_app,subst_op,subst_op]
  exact .refl

end Local
end Languages.SystemF.WithST
