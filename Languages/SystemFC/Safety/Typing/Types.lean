import Languages.SystemFC.Safety.Typing.Inversion

/-! Simultaneous type substitution and uniqueness of argument sequences for type constants. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding
variable {E : Syntax}
variable {n m p q : Nat} {h j : TyConst E}

theorem appsSucc (h : TyConst E) (xs : Fin (p+1) → Ty E n) :
    tyApps h xs = tyapp (tyApps h (fun i : Fin p => xs i.castSucc)) (xs (Fin.last p)) := by
  unfold tyApps
  rw [List.ofFn_add (n := p) (m := 1),List.foldl_append,List.ofFn_succ]
  rfl

theorem appsInj {xs : Fin p → Ty E n} {ys : Fin q → Ty E n}
    (e : tyApps h xs = tyApps j ys) : h = j ∧ p = q ∧ HEq xs ys := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero =>
      have eq : xs = ys := funext fun i => nomatch i
      exact ⟨constInj (n := n) e,rfl,heq_of_eq eq⟩
    | succ q => rw [appsSucc j ys] at e; cases e
  | succ p ih =>
    rw [appsSucc] at e
    cases q with
    | zero => cases e
    | succ q =>
      rw [appsSucc j ys] at e
      obtain ⟨ab,cd⟩ := appInj e
      obtain ⟨hj,rfl,eq⟩ := ih ab
      refine ⟨hj,rfl,heq_of_eq (funext ?_)⟩
      exact Fin.lastCases cd (congrFun (eq_of_heq eq))

theorem appsEq {xs ys : Fin p → Ty E n} (e : tyApps h xs = tyApps j ys) :
    h = j ∧ xs = ys :=
  ⟨(appsInj e).1,eq_of_heq (appsInj e).2.2⟩

def up (σ : Fin n → Ty E m) : Fin (n+1) → Ty E (m+1) :=
  snoc (fun i => renameTy Fin.castSucc (σ i)) (tvar (Fin.last m))

variable (σ : Fin n → Ty E m)

theorem substId (a : Ty E n) : substTy tvar a = a := by
  refine Eq.trans ?_ (V.subst_id _ a)
  unfold substTy
  congr 1
  funext v h i
  cases v <;> first | rfl | contradiction

theorem substComp (τ : Fin m → Ty E p) (a : Ty E n) :
    substTy τ (substTy σ a) = substTy (fun i => substTy τ (σ i)) a := by
  unfold substTy
  erw [Visibility.subst_subst]
  congr 1
  funext v h i
  cases v <;> first | contradiction | rfl

private theorem substChild {γ δ : V.Scope .ty} {x : Ty E n}
    {a : scope n 0 0 = γ} {b : scope m 0 0 = δ}
    {f : V.Sub (ops ⊕ₛ E) .ty γ δ}
    (eq : ∀ i, HEq (f .ty trivial (Fin.cast (congrFun (congrFun a .ty) trivial) i)) (σ i)) :
    (V.sub (ops ⊕ₛ E)).run f (inScope x a) = inScope (substTy σ x) b := by
  cases a; cases b
  unfold substTy
  change V.subst _ f x = _
  congr 1
  funext v h i
  cases v <;> first | contradiction | exact eq_of_heq (eq i)

private theorem renameChild {δ : V.Scope .ty} {a : Ty E m} {ρ : Fin m → Fin p}
    {f : V.Ren .ty (scope m 0 0) δ} (e : δ = scope p 0 0)
    (eq : ∀ i, (f .ty trivial i).val = (ρ i).val) :
    HEq (V.rename (ops ⊕ₛ E) f a) (renameTy ρ a) := by
  cases e
  apply heq_of_eq
  unfold renameTy
  congr 1
  funext v h i
  cases v <;> first | contradiction | exact Fin.ext (eq i)

theorem renameId (a : Ty E m) : renameTy id a = a := by
  refine Eq.trans ?_ (V.rename_id _ a)
  unfold renameTy
  congr 1
  funext v h i
  cases v <;> first | contradiction | rfl

local macro "freeChild" : tactic => `(tactic| (
  apply substChild
  intro j
  dsimp only [Visibility.sub, Visibility.scopes, Signature.sum, ops, Sum.elim, slot]
  erw [Fin.addCases_left]
  refine HEq.trans ?_ (heq_of_eq (renameId _))
  apply renameChild
  · funext v h; cases v <;> first | rfl | contradiction
  · intro; rfl))

theorem substApp (a b : Ty E n) :
    substTy σ (tyapp a b) = tyapp (substTy σ a) (substTy σ b) := by
  unfold substTy tyapp Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i
  cases i <;> freeChild

theorem substFamily {f : Symbol (.family p)} (xs : Fin p → Ty E n) :
    substTy σ (family f xs) = family f (fun i => substTy σ (xs i)) := by
  unfold substTy family Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i
  freeChild

private theorem varChild {δ : V.Scope .ty} {i : Fin (δ .ty trivial)} {j : Fin m}
    (e : δ = scope m 0 0) (eq : i.val = j.val) :
    HEq ((ops ⊕ₛ E).var (s := .ty) (γ := δ) ⟨⟨trivial⟩,i⟩) (tvar (E := E) j) := by
  cases e
  cases (show i = j from Fin.ext eq)
  rfl

theorem substAll (k : Kind) (a : Ty E (n+1)) :
    substTy σ (all k a) = all k (substTy (up σ) a) := by
  unfold substTy all Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i
  apply substChild
  intro j
  change Fin (n+1) at j
  cases j using Fin.lastCases with
  | cast i =>
    dsimp only [Visibility.sub, Visibility.scopes, Signature.sum, ops, Sum.elim, slot, up]
    erw [Fin.addCases_left,snoc_castSucc]
    apply renameChild
    · funext v h; cases v <;> first | rfl | contradiction
    · intro; rfl
  | last =>
    dsimp only [Visibility.sub, Visibility.scopes, Signature.sum, ops, Sum.elim, slot, up]
    erw [Fin.addCases_right (m := n) (0 : Fin 1),snoc_last]
    apply varChild
    · funext v h; cases v <;> first | rfl | contradiction
    · rfl

theorem substHead {γ δ : V.Scope .head}
    {a : scope 0 0 0 = γ} {b : scope 0 0 0 = δ}
    {f : V.Sub (ops ⊕ₛ E) .head γ δ} :
    (V.sub (ops ⊕ₛ E)).run f (inScope h a) = inScope h b := by
  cases a; cases b
  refine Eq.trans ?_ (V.subst_id _ h)
  change V.subst _ f h = _
  congr 1
  funext v hv
  cases v <;> contradiction

theorem substConstant (h : TyConst E) : substTy σ (constant h) = constant h := by
  unfold substTy constant Visibility.subst
  erw [Signature.Action.run_node]
  congr 1
  funext i
  exact substHead

theorem substApps (h : TyConst E) (xs : Fin p → Ty E n) :
    substTy σ (tyApps h xs) = tyApps h (fun i => substTy σ (xs i)) := by
  induction p with
  | zero => exact substConstant σ h
  | succ p ih => rw [appsSucc,substApp,ih,appsSucc (p := p)]

theorem renameAsSubst (ρ : Fin n → Fin m) (a : Ty E n) :
    renameTy ρ a = substTy (fun i => tvar (ρ i)) a := by
  refine Eq.trans (substId _).symm ?_
  unfold substTy renameTy
  erw [Visibility.subst_rename]
  congr 1
  funext v h i
  cases v <;> first | contradiction | rfl

theorem substWeak (τ : Fin (n+1) → Ty E m) (a : Ty E n) :
    substTy τ (renameTy Fin.castSucc a) = substTy (fun i => τ i.castSucc) a := by
  rw [renameAsSubst,substComp]; rfl

/-- Instantiating a universal type's body puts the type argument last in the substitution lifted
under the binder. -/
theorem instLast (x : Ty E m) (T : Ty E (n+1)) :
    substTy (snoc tvar x) (substTy (up σ) T) = substTy (snoc σ x) T := by
  rw [substComp]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp only [up,snoc_last]; exact snoc_last _ _
  | cast i => simp only [up,snoc_castSucc,substWeak,substId]

theorem familyInj {f : Symbol (.family p)} {xs ys : Fin p → Ty E n}
    (e : family f xs = family f ys) : xs = ys :=
  funext fun i => unScope (congrFun (eq_of_heq (Tree.node.inj e).2) i)

theorem scopeRoundTrip {s : Cat} {γ δ : V.Scope s} {a : (ops ⊕ₛ E).Term s γ}
    {e : γ = δ} : inScope (inScope a e) e.symm = a := by cases e; rfl

private theorem scopeHEq {s : Cat} {γ δ : V.Scope s} {a : (ops ⊕ₛ E).Term s γ}
    {e : γ = δ} : HEq a (inScope a e) := by cases e; rfl

private theorem tyIndex {γ : V.Scope .ty} (e : γ = scope n 0 0) :
    (⟨Cat.ty,γ⟩ : Sigma V.Scope) = ⟨Cat.ty,scope n 0 0⟩ := by rw [e]

/-- For types in extension syntax, the extension supplies one layer of the proof. -/
theorem tyInduction (P : ∀ {n}, Ty E n → Prop)
    (tv : ∀ {n} (i : Fin n), P (tvar i))
    (hd : ∀ {n} h, P (n := n) (constant h))
    (ap : ∀ {n} (a b : Ty E n), P a → P b → P (tyapp a b))
    (bind : ∀ {n} k (a : Ty E (n+1)), P a → P (all k a))
    (fam : ∀ {n p} (f : Symbol (.family p)) (xs : Fin p → Ty E n),
      (∀ i, P (xs i)) → P (family f xs))
    (ext : ∀ {n} (a : E.Op .ty) cs, P (n := n) (.node (.inr (.inr a)) cs))
    (a : Ty E n) : P a := by
  refine Tree.rec (R := (ops ⊕ₛ E).container)
    (motive := fun i t => ∀ {n} (a : Ty E n), i = ⟨Cat.ty,scope n 0 0⟩ → HEq t a → P a)
    ?_ a a rfl HEq.rfl
  rintro _ s cs ih n a rfl he
  cases he
  rcases s with v | (op | e)
  · have eq : cs = (fun i => Empty.elim i) := funext fun i => nomatch i
    rw [eq]
    exact tv v.2
  · cases op with
    | constant =>
      let h : TyConst E := inScope (cs ())
      have eq : constant (n := n) h = .node (.inr (.inl .constant)) cs := by
        unfold constant Signature.node
        congr 1; funext i; cases i; exact scopeRoundTrip
      rw [← eq]; exact hd h
    | tyapp =>
      let l : Ty E n := inScope (cs true)
      let r : Ty E n := inScope (cs false)
      have eq : tyapp l r = .node (.inr (.inl .tyapp)) cs := by
        unfold tyapp Signature.node
        congr 1; funext i; cases i <;> exact scopeRoundTrip
      rw [← eq]
      refine ap l r (ih true l ?_ scopeHEq) (ih false r ?_ scopeHEq)
      all_goals apply tyIndex; funext v h; cases v <;> first | rfl | contradiction
    | all k =>
      let x : Ty E (n+1) := inScope (cs ())
      have eq : all k x = .node (.inr (.inl (.all k))) cs := by
        unfold all Signature.node
        congr 1; funext i; cases i; exact scopeRoundTrip
      rw [← eq]
      refine bind k x (ih () x ?_ scopeHEq)
      apply tyIndex; funext v h; cases v <;> first | rfl | contradiction
    | @family p f =>
      let xs : Fin p → Ty E n := fun i => inScope (cs i)
      have eq : family f xs = .node (.inr (.inl (.family f))) cs := by
        unfold family Signature.node
        congr 1; funext i; exact scopeRoundTrip
      rw [← eq]
      refine fam f xs fun i => ih i (xs i) ?_ scopeHEq
      apply tyIndex; funext v h; cases v <;> first | rfl | contradiction
  · exact ext e cs

end Languages.SystemFC.Base
