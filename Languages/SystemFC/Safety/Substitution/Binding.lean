import Languages.SystemFC.Safety.Typing.Types

/-! Simultaneous substitution for three variable sorts. Under a branch weaken existing images by
each sort's binder count and map newly introduced variables to variables in the same
positions. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding

variable {E : Syntax}
variable {n u m p v w b c d : Nat}
  (σ : Fin n → Ty E p) (τ : Fin u → Co E p v) (θ : Fin m → Tm E p v w)

def substCo (g : Co E n u) : Co E p v :=
  V.subst (ops ⊕ₛ E) (fun
    | .ty,_ => fun i => inScope (σ i)
    | .co,_ => τ
    | .head,h | .tm,h | .globalDecl,h | .localDecl,h | .subject,h => nomatch h) g

def renameTm (f : Fin n → Fin p) (g : Fin u → Fin v) (h : Fin m → Fin w)
    (e : Tm E n u m) : Tm E p v w :=
  V.rename (ops ⊕ₛ E) (fun
    | .ty,_ => f
    | .co,_ => g
    | .tm,_ => h
    | .head,h | .globalDecl,h | .localDecl,h | .subject,h => nomatch h) e

def upTy (b : Nat) : Fin (n+b) → Ty E (p+b) :=
  joinVec (fun i => renameTy (Fin.castAdd b) (σ i)) (fun j => tvar (j.natAdd p))
def upCo (b c : Nat) : Fin (u+c) → Co E (p+b) (v+c) :=
  joinVec (fun i => renameCo (Fin.castAdd b) (Fin.castAdd c) (τ i)) (fun j => cvar (j.natAdd v))
def upTm (b c d : Nat) : Fin (m+d) → Tm E (p+b) (v+c) (w+d) :=
  joinVec (fun i => renameTm (Fin.castAdd b) (Fin.castAdd c) (Fin.castAdd d) (θ i))
    (fun j => var (j.natAdd w))

theorem substInst (a : Ty E n) (t : Ty E (n+1)) :
    substTy σ (substTy (snoc tvar a) t) =
    substTy (snoc tvar (substTy σ a)) (substTy (up σ) t) := by
  rw [instLast,substComp]
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp only [snoc_last,snoc_castSucc] <;> rfl

private theorem castVar {s : Cat} {γ δ : V.Scope s} {hv : V.sees s s}
    {i : Fin (γ s hv)} {j : Fin (δ s hv)} {e : γ = δ} (eq : j.val = i.val) :
    (ops ⊕ₛ E).var (γ := δ) ⟨⟨hv⟩,j⟩ =
      inScope ((ops ⊕ₛ E).var (γ := γ) ⟨⟨hv⟩,i⟩) e := by
  cases e; cases Fin.ext eq; rfl

theorem renameCoSub (f : Fin n → Fin p) (h : Fin u → Fin v) (g : Co E n u) :
    renameCo f h g = substCo (tvar ∘ f) (cvar ∘ h) g := by
  refine Eq.trans (V.subst_id _ _).symm ?_
  unfold renameCo substCo
  erw [Visibility.subst_rename]
  congr 1
  funext s hv i
  cases s <;> first | contradiction | rfl | (dsimp only [Visibility.sr,Visibility.idSub,Function.comp_apply,tvar]; apply castVar; rfl)

theorem renameTmSub (f : Fin n → Fin p) (g : Fin u → Fin v) (h : Fin m → Fin w)
    (e : Tm E n u m) :
    renameTm f g h e = subst (tvar ∘ f) (cvar ∘ g) (var ∘ h) e := by
  refine Eq.trans (V.subst_id _ _).symm ?_
  unfold renameTm subst
  erw [Visibility.subst_rename]
  congr 1
  funext s hv i
  cases s <;> first | contradiction | rfl | (dsimp only [Visibility.sr,Visibility.idSub,Function.comp_apply,tvar,cvar]; apply castVar; rfl)

theorem closedCo (g : Co E 0 0) :
    substCo σ τ (renameCo Fin.elim0 Fin.elim0 g) = renameCo Fin.elim0 Fin.elim0 g := by
  rw [renameCoSub (p := p) (v := v)]
  unfold substCo renameCo
  erw [Visibility.subst_rename]
  congr 1
  funext s hv i
  cases s <;> first | contradiction | exact Fin.elim0 i

theorem closedTy (a : Ty E 0) :
    substTy σ (renameTy Fin.elim0 a) = renameTy Fin.elim0 a := by
  rw [renameAsSubst,substComp,renameAsSubst]
  congr 1
  funext i; nomatch i

private theorem child {s : Cat} {γ δ γ' δ' : V.Scope s}
    {a : γ = γ'} {b : δ = δ'} {x : (ops ⊕ₛ E).Term s γ}
    {f : V.Sub (ops ⊕ₛ E) s γ' δ'} {h : V.Sub (ops ⊕ₛ E) s γ δ}
    (eq : ∀ v hv i, HEq (f v hv (Fin.cast (congrFun (congrFun a v) hv) i)) (h v hv i)) :
    (V.sub (ops ⊕ₛ E)).run f (inScope x a) = inScope (V.subst _ h x) b := by
  cases a; cases b
  have : f = h := funext fun v => funext fun hv => funext fun i => eq_of_heq (eq v hv i)
  rw [this]; rfl

private theorem weak {s : Cat} {γ δ γ' δ' : V.Scope s}
    {x : (ops ⊕ₛ E).Term s γ} {y : (ops ⊕ₛ E).Term s γ'}
    {f : V.Ren s γ' δ'} {h : V.Ren s γ δ}
    (a : γ = γ') (b : δ = δ') (e : HEq y x)
    (eq : ∀ v hv i, (f v hv (Fin.cast (congrFun (congrFun a v) hv) i)).val = (h v hv i).val) :
    HEq (V.rename (ops ⊕ₛ E) f y) (V.rename _ h x) := by
  cases a; cases b; cases e
  have : f = h := funext fun v => funext fun hv => funext fun i => Fin.ext (eq v hv i)
  rw [this]

private theorem newVar {s : Cat} {γ δ : V.Scope s} {hv : V.sees s s}
    {i : Fin (γ s hv)} {j : Fin (δ s hv)} (e : γ = δ) (eq : i.val = j.val) :
    HEq ((ops ⊕ₛ E).var (γ := γ) ⟨⟨hv⟩,i⟩)
      ((ops ⊕ₛ E).var (γ := δ) ⟨⟨hv⟩,j⟩) := by
  cases e; cases Fin.ext eq; rfl

theorem weakId {s : Cat} {γ δ : V.Scope s} {x : (ops ⊕ₛ E).Term s γ}
    {f : V.Ren s γ δ} (e : γ = δ) (eq : ∀ v hv i, (f v hv i).val = i.val) :
    HEq (V.rename (ops ⊕ₛ E) f x) x := by
  cases e
  have : f = V.idRen _ _ := funext fun v => funext fun hv => funext fun i => Fin.ext (eq v hv i)
  rw [this,V.rename_id]

private theorem unscopeHEq {s : Cat} {γ δ : V.Scope s} {x : (ops ⊕ₛ E).Term s γ}
    {e : γ = δ} : HEq (inScope x e) x := by cases e; rfl

scoped macro "freeSub" : tactic => `(tactic| (
  apply child
  intro v hv i
  cases v <;> try contradiction
  all_goals
    dsimp only [Visibility.sub, Visibility.scopes, Signature.sum, ops, Sum.elim, slot]
    erw [Fin.addCases_left]
    refine HEq.trans (weakId ?_ ?_) ?_
    · funext t ht; cases t <;> first | contradiction | rfl
    · intro t ht j; cases t <;> first | contradiction | rfl
    · first | rfl | exact unscopeHEq | exact HEq.trans unscopeHEq unscopeHEq.symm))

theorem substRefl (a : Ty E n) :
    substCo σ τ (refl a) = refl (substTy σ a) := by
  unfold substCo refl Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; freeSub

theorem substSym (g : Co E n u) :
    substCo σ τ (sym g) = sym (substCo σ τ g) := by
  unfold substCo sym Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; freeSub

local macro "boundSub " n:term:max u:term:max m:term:max b:term:max c:term:max d:term:max : tactic => `(tactic| (
  apply child
  intro v hv i
  cases v <;> try contradiction
  case' ty => change Fin ($n+$b) at i
  case' co => change Fin ($u+$c) at i
  try case' tm => change Fin ($m+$d) at i
  all_goals
    cases i using Fin.addCases <;>
      dsimp only [Visibility.sub, Visibility.scopes, Signature.sum, ops, Sum.elim, slot,
        upTy,upCo,upTm,joinVec]
    · erw [Fin.addCases_left,Fin.addCases_left]
      try refine HEq.trans ?_ unscopeHEq.symm
      first | unfold renameTy | unfold renameCo | unfold renameTm
      refine weak ?_ ?_ ?_ ?_
      · funext t ht; cases t <;> first | contradiction | rfl
      · funext t ht; cases t <;> first | contradiction | rfl
      · first | rfl | exact unscopeHEq
      · intro t ht j; cases t <;> first | contradiction | rfl
    · erw [Fin.addCases_right,Fin.addCases_right]
      try refine HEq.trans ?_ unscopeHEq.symm
      first | unfold tvar | unfold cvar | unfold var
      apply newVar
      · funext t ht; cases t <;> first | contradiction | rfl
      · rfl))

theorem substCases {z} (ks : Alternatives z) (b c d : Fin z → Nat) (A : Ty E n)
    (e : Tm E n u m) (rhs : ∀ i, Tm E (n+b i) (u+c i) (m+d i)) :
    subst σ τ θ (cases ks b c d A e rhs) =
      cases ks b c d (substTy σ A) (subst σ τ θ e)
        (fun i => subst (upTy σ (b i)) (upCo τ (b i) (c i)) (upTm θ (b i) (c i) (d i)) (rhs i)) := by
  unfold subst cases Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  rcases i with (_ | _) | j
  · freeSub
  · freeSub
  · boundSub n u m (b j) (c j) (d j)

local macro "mapNode " op:ident : tactic => `(tactic| (
  try unfold subst
  try unfold substCo
  unfold $op:ident Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  first | freeSub | cases i <;> freeSub))

variable (a b' : Ty E n) (g h : Co E n u) (e x : Tm E n u m)

theorem substPhantom : substCo σ τ (phantom a b') = phantom (substTy σ a) (substTy σ b') := by
  mapNode phantom
theorem substTrans : substCo σ τ (trans g h) = trans (substCo σ τ g) (substCo σ τ h) := by
  mapNode trans
theorem substAppCo : substCo σ τ (appCo g h) = appCo (substCo σ τ g) (substCo σ τ h) := by
  mapNode appCo
theorem substFamilyCo {f : Symbol (.family b)} (gs : Fin b → Co E n u) :
    substCo σ τ (familyCo f gs) = familyCo f (fun i => substCo σ τ (gs i)) := by
  mapNode familyCo
theorem substAxiomCo {f : Symbol (.axiomName b)} (as : Fin b → Ty E n) :
    substCo σ τ (axiomCo f as) = axiomCo f (fun i => substTy σ (as i)) := by
  mapNode axiomCo
theorem substTyConCo (j) (gs : Fin b → Co E n u) :
    substCo σ τ (tyConCo b j gs) = tyConCo b j (fun i => substCo σ τ (gs i)) := by
  unfold substCo tyConCo Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  rcases i with i | i
  · exact substHead
  · freeSub
theorem substNth (i : Nat) (pos : 0 < i) :
    substCo σ τ (nth i g pos) = nth i (substCo σ τ g) pos := by mapNode nth
theorem substLeft : substCo σ τ (left g) = left (substCo σ τ g) := by mapNode left
theorem substRight : substCo σ τ (right g) = right (substCo σ τ g) := by mapNode right
theorem substSub : substCo σ τ (sub g) = sub (substCo σ τ g) := by mapNode sub
theorem substInstCo : substCo σ τ (inst g a) = inst (substCo σ τ g) (substTy σ a) := by
  mapNode inst
theorem substAppTm : subst σ τ θ (app e x) = app (subst σ τ θ e) (subst σ τ θ x) := by
  mapNode app
theorem substTapp : subst σ τ θ (tapp e a) = tapp (subst σ τ θ e) (substTy σ a) := by
  mapNode tapp
theorem substCapp : subst σ τ θ (capp e g) = capp (subst σ τ θ e) (substCo σ τ g) := by
  mapNode capp
theorem substCast : subst σ τ θ (castTm e g) = castTm (subst σ τ θ e) (substCo σ τ g) := by
  mapNode castTm
theorem substContra : subst σ τ θ (contra g a) = contra (substCo σ τ g) (substTy σ a) := by
  mapNode contra
theorem substData (i) : subst σ τ θ (dataCon i) = dataCon i := by
  unfold subst dataCon Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext j; nomatch j

theorem upOne : upTy σ 1 = up σ := by
  funext i
  cases i using Fin.lastCases <;> simp only [upTy,joinVec,addCases_one,up,snoc_castSucc,snoc_last] <;> rfl

theorem upZero : upTy σ 0 = σ := by
  funext i
  unfold upTy joinVec
  erw [Fin.addCases_left]
  exact renameId _

theorem substLam (t : Tm E n u (m+1)) :
    subst σ τ θ (lam a t) = lam (substTy σ a) (subst (upTy σ 0) (upCo τ 0 0) (upTm θ 0 0 1) t) := by
  unfold subst lam Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i; cases i
  · boundSub n u m 0 0 1
  · freeSub

theorem substTabs (k) (t : Tm E (n+1) u m) :
    subst σ τ θ (tabs k t) = tabs k (subst (upTy σ 1) (upCo τ 1 0) (upTm θ 1 0 0) t) := by
  unfold subst tabs Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  boundSub n u m 1 0 0

theorem substCabs (k r) (t : Tm E n (u+1) m) :
    subst σ τ θ (cabs k r a b' t) = cabs k r (substTy σ a) (substTy σ b')
      (subst (upTy σ 0) (upCo τ 0 1) (upTm θ 0 1 0) t) := by
  unfold subst cabs Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  rcases i with (_ | _) | j
  · freeSub
  · freeSub
  · boundSub n u m 0 1 0

theorem substAllCo (k) (t : Co E (n+1) u) :
    substCo σ τ (allCo k t) = allCo k (substCo (upTy σ 1) (upCo τ 1 0) t) := by
  unfold substCo allCo Visibility.subst
  erw [Signature.Action.run_node]
  congr 1; funext i
  boundSub n u 0 1 0 0

end Languages.SystemFC.Base
