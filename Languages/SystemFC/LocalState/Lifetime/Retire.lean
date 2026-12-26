import Languages.SystemFC.LocalState.Store.Heap

/-! Region exit binds no variables. It commutes with type substitution and fixes the image of
public syntax under injection. Type constructor declarations and both sides of axioms belong
to this image. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {n u m p b c d : Nat} (r : Nat)

theorem retire_scope {s} {γ δ : V.Scope s} (x : (S).Term s γ) (e : γ = δ) :
    retire r (inScope x e) = inScope (retire r x) e := by cases e; rfl

theorem retire_public {i} (x : Tree (SystemFC.ops ⊕ₛ source).container i) :
    retire r (Signature.extendRight Runtime.ops x) = Signature.extendRight Runtime.ops x := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    rcases a with v | a | a
    · rfl
    all_goals exact congrArg (Tree.node _) (funext ih)

private theorem retireAction {M : Signature.Env V.scopes} (a : (S).Action M)
    (map : ∀ {s γ δ}, M s γ δ → M s γ δ)
    (image : ∀ {s γ δ} (f : M s γ δ) x, retire r (a.image f x) = a.image (map f) x)
    (lift : ∀ {s γ δ} (f : M s γ δ) q, map (a.lift q f) = a.lift q (map f))
    {i} (x : Tree (S).container i) {δ} (f : M i.1 i.2 δ) :
    retire r (a.run f x) = a.run (map f) (retire r x) := by
  induction x with
  | @node i op cs ih =>
    rcases i with ⟨s,γ⟩
    rcases op with v | o
    · exact image f v
    have h (j) := (ih j (a.lift (((S).children o).2 j) f)).trans
      (congrArg (fun k => a.run k (retire r (cs j))) (lift f _))
    rcases o with o | o | o
    · exact congrArg (Tree.node _) (funext h)
    · exact congrArg (Tree.node _) (funext h)
    cases o <;> first | exact congrArg (Tree.node _) (funext h)
                      | exact congrArg (Tree.node _) (funext fun i => nomatch i)

theorem retireRename {s γ δ} (ρ : V.Ren s γ δ) (x : (S).Term s γ) :
    retire r (V.rename S ρ x) = V.rename S ρ (retire r x) :=
  retireAction r (V.ren S) id (by intros; rfl) (by intros; rfl) x ρ

theorem retireTyRename (ρ : Fin n → Fin p) (A : Ty ops n) :
    retire r (renameTy ρ A) = renameTy ρ (retire r A) := retireRename r _ _

theorem retireSubst (σ : Fin n → Ty ops p) (A : Ty ops n) :
    retire r (substTy σ A) = substTy (fun i => retire r (σ i)) (retire r A) := by
  let map : ∀ {s γ δ}, V.Sub S s γ δ → V.Sub S s γ δ :=
    fun f a h i => retire r (f a h i)
  have lift {s γ δ} (f : V.Sub S s γ δ) (q) :
      map ((V.sub S).lift q f) = (V.sub S).lift q (map f) := by
    funext a h i
    cases i using Fin.addCases <;>
      simp only [map,Visibility.sub,Visibility.scopes,Fin.addCases_left,Fin.addCases_right]
    · exact retireRename ..
    · rfl
  unfold substTy
  refine (retireAction r (V.sub S) map (by intros; rfl) lift A _).trans ?_
  unfold Visibility.subst
  congr 1
  funext a h; cases a <;> first | contradiction | rfl

theorem retireHead (h : TyConst ops) : retire r h = h := by
  rcases h with ⟨v|a|a|a,cs⟩
  · nomatch v.1.down
  all_goals cases a <;> exact congrArg (Tree.node _) (funext fun i => nomatch i)

theorem retireConstant (h : TyConst ops) :
    retire r (constant (n := n) h) = constant h := by
  apply congrArg (Tree.node _)
  funext i
  cases i
  exact (retire_scope r h _).trans (congrArg (fun x => inScope x _) (retireHead r h))

theorem retireApp (A B : Ty ops n) :
    retire r (tyapp A B) = tyapp (retire r A) (retire r B) := by
  apply congrArg (Tree.node _)
  funext i; cases i <;> exact retire_scope ..

theorem retireAll (k) (A : Ty ops (n+1)) : retire r (all k A) = all k (retire r A) := by
  apply congrArg (Tree.node _)
  funext i; cases i; exact retire_scope ..

theorem retireFamily (f : Symbol (.family p)) (xs : Fin p → Ty ops n) :
    retire r (family f xs) = family f (fun i => retire r (xs i)) := by
  apply congrArg (Tree.node _)
  funext i; exact retire_scope ..

theorem retireApps (h : TyConst ops) (xs : Fin p → Ty ops n) :
    retire r (tyApps h xs) = tyApps h (fun i => retire r (xs i)) := by
  induction p with
  | zero => exact retireConstant ..
  | succ p ih => rw [Base.appsSucc,Base.appsSucc,retireApp,ih]

theorem retireInst (T : Ty ops n) (A : Ty ops (n+1)) :
    retire r (substTy (snoc tvar T) A) = substTy (snoc tvar (retire r T)) (retire r A) := by
  rw [retireSubst]
  congr 1
  funext i; cases i using Fin.lastCases <;> simp only [snoc_last,snoc_castSucc] <;> rfl

theorem retireRegion (t : Nat) (ne : t ≠ r) :
    retire r (region (E := ops) (n := n) (.live t)) = region (.live t) := by
  change region (E := ops) (n := n) (if t = r then Region.retired t else .live t) = _
  simp only [ne,↓reduceIte]

theorem retireSelf :
    retire r (region (E := ops) (n := n) (.live r)) = region (.retired r) := by
  change region (E := ops) (n := n) (if r = r then Region.retired r else .live r) = _
  simp

end Languages.SystemFC.WithST
