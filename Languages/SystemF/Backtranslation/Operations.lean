import Languages.SystemF.Backtranslation.Terms

/-! Express the operations of §6.2 as closed old-language terms. Reads and writes call
continuation-passing functions in the reference. A non-strict update stores the update term in
the read continuation. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding
private abbrev F := WithFix.parts
local notation "T" => Closed Fix.ops
local infixr:65 " ⇒ₜ " => arr
local infixl:70 " ·ₐ " => app
local notation "X" => tvar (E := Fix.ops)
local notation "U" => WithFix.U

private abbrev B (n : Nat) := substTy (Fin.elim0 : Fin 0 → Ty Fix.ops n) boolean
private abbrev unit (n : Nat) := substTy (Fin.elim0 : Fin 0 → Ty Fix.ops n) U
private abbrev allocator {n} (d : Ty Fix.ops n) := substTy (fun _ => d) alloc
private abbrev action {n} (d b : Ty Fix.ops n) := binary act d b
private abbrev cell {n} (d b : Ty Fix.ops n) := binary ref d b

private theorem action_eq {n} (d b : Ty Fix.ops n) :
    action d b = (allocator d ⇒ₜ (b ⇒ₜ d) ⇒ₜ d) := by
  unfold action binary act allocator
  rw [F.subst_arr,F.subst_arr,F.subst_arr,F.subst_subst]
  rfl

def trueOrFalse (b : Bool) : T :=
  tabs (lam (X 0) (lam (X 0) (var (if b then 0 else 1))))

def unitCase : T := tabs (lam (unit 1) (lam (X 0) (tapp (var 0) (X 0) ·ₐ var 1)))
def boolCase : T :=
  tabs (lam (B 1) (lam (X 0) (lam (X 0) (tapp (var 0) (X 0) ·ₐ var 1 ·ₐ var 2))))

def pureAction : T :=
  tabs (tabs (lam (X 1) (lam (allocator (X 0)) (lam (X 1 ⇒ₜ X 0) (var 2 ·ₐ var 0)))))

def bindAction : T :=
  tabs (tabs (tabs (lam (action (X 0) (X 1)) (lam (X 1 ⇒ₜ action (X 0) (X 2))
    (lam (allocator (X 0)) (lam (X 2 ⇒ₜ X 0)
      (var 0 ·ₐ var 2 ·ₐ lam (X 1) (var 1 ·ₐ var 4 ·ₐ var 2 ·ₐ var 3))))))))

def newAction : T :=
  tabs (tabs (lam (X 0) (lam (allocator (X 1)) (lam (cell (X 1) (X 0) ⇒ₜ X 1)
    (tapp (var 1) (X 0) ·ₐ var 0 ·ₐ var 2)))))

def fields {m} (body : Tm Fix.ops 2 (m+3)) : Tm Fix.ops 2 m :=
  lam (number 2) (lam ((X 1 ⇒ₜ X 0) ⇒ₜ X 0) (lam (X 1 ⇒ₜ X 0 ⇒ₜ X 0) body))

def readAction : T :=
  tabs (tabs (lam (cell (X 0) (X 1))
    (tapp (var 0) (action (X 0) (X 1)) ·ₐ fields
      (lam (allocator (X 0)) (lam (X 1 ⇒ₜ X 0) (var 2 ·ₐ var 5))))))

def idAt {m} : Tm Fix.ops 2 m := tabs (lam (X 2) (var (Fin.last m)))

def writeAction : T :=
  tabs (tabs (lam (cell (X 0) (X 1)) (lam (X 1)
    (tapp (var 0) (action (X 0) (unit 2)) ·ₐ fields
      (lam (allocator (X 0)) (lam (unit 2 ⇒ₜ X 0) (var 4 ·ₐ var 1 ·ₐ (var 6 ·ₐ idAt))))))))

def operation {m} (q : T) : Tm Fix.ops 2 m :=
  tapp (tapp (SystemF.subst Fin.elim0 Fin.elim0 q) (X 0)) (X 1)

/-- As in the non-strict branch of `update`, include the reference expression in both read and
write. -/
def modifyAction : T :=
  tabs (tabs (lam (cell (X 0) (X 1)) (lam (X 1 ⇒ₜ X 1)
    (tapp (operation bindAction) (unit 2) ·ₐ (operation readAction ·ₐ var 0) ·ₐ
      lam (X 1) (operation writeAction ·ₐ var 0 ·ₐ (var 1 ·ₐ var 2))))))

private abbrev HasType (p : ST.Prim) (q : T) :=
  F.Has Fin.elim0 q (backTy (ST.scheme p))

private theorem closed (A : Ty Fix.ops 0) : substTy (p := 0) Fin.elim0 A = A := by
  rw [show (Fin.elim0 : Fin 0 → Ty Fix.ops 0) = tvar from funext fun i => nomatch i]
  exact F.subst_id A

private theorem typed_unit : HasType .unitVal WithFix.identity := by
  change F.Has Fin.elim0 WithFix.identity (substTy Fin.elim0 U)
  rw [closed]
  exact F.tabsTy (F.lamTy (F.varTy (snoc (F.weaken Fin.elim0) (X 0)) 0))

private theorem typed_bool (b) : HasType (.boolVal b) (trueOrFalse b) := by
  change F.Has Fin.elim0 (trueOrFalse b) (substTy Fin.elim0 boolean)
  rw [closed]
  cases b <;> apply F.tabsTy <;> apply F.lamTy <;> apply F.lamTy <;> apply F.varTy

private theorem typed_unitCase : HasType .caseUnit unitCase := by
  unfold HasType unitCase
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_unit]
  apply F.tabsTy; apply F.lamTy; apply F.lamTy
  let Γ := snoc (snoc (F.weaken (Fin.elim0 : Env Fix.ops 0 0)) (unit 1)) (X 0)
  have a : F.Has Γ (var 0) (substTy Fin.elim0 U) := F.varTy Γ 0
  have t := F.specialize a (X 0)
  rw [F.subst_arr] at t
  exact F.appTy t (F.varTy Γ 1)

private theorem typed_boolCase : HasType .caseBool boolCase := by
  unfold HasType boolCase
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_bool]
  apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.lamTy
  let Γ := snoc (snoc (snoc (F.weaken (Fin.elim0 : Env Fix.ops 0 0)) (B 1)) (X 0)) (X 0)
  have a : F.Has Γ (var 0) (substTy Fin.elim0 boolean) := F.varTy Γ 0
  have t := F.specialize a (X 0)
  rw [F.subst_arr,F.subst_arr] at t
  exact F.appTy (F.appTy t (F.varTy Γ 1)) (F.varTy Γ 2)

private theorem typed_pure : HasType .pure pureAction := by
  unfold HasType pureAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,action_eq]
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.lamTy
  apply F.appTy (A := X 1) <;> apply F.varTy

private theorem typed_bind : HasType .bind bindAction := by
  unfold HasType bindAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,action_eq]
  apply F.tabsTy; apply F.tabsTy; apply F.tabsTy
  apply F.lamTy; apply F.lamTy; apply F.lamTy; apply F.lamTy
  apply F.appTy (A := X 1 ⇒ₜ X 0)
  · apply F.appTy (A := allocator (X 0)) <;> apply F.varTy
  · apply F.lamTy
    apply F.appTy (A := X 2 ⇒ₜ X 0)
    · apply F.appTy (A := allocator (X 0))
      · apply F.appTy (A := X 1) <;> apply F.varTy
      · apply F.varTy
    · apply F.varTy

private theorem typed_new : HasType .newSTRef newAction := by
  unfold HasType newAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,backTy_ref,action_eq]
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.lamTy
  let Γ := snoc (snoc (snoc (F.weaken (F.weaken (Fin.elim0 : Env Fix.ops 0 0))) (X 0))
    (allocator (X 1))) (cell (X 1) (X 0) ⇒ₜ X 1)
  have a : F.Has Γ (var 1) (substTy (fun _ : Fin 1 => X 1) alloc) := F.varTy Γ 1
  have t := F.specialize a (X 0)
  simp only [F.subst_arr] at t
  have eq : (fun _ : Fin 1 => (X 1 : Ty Fix.ops 2)) = snoc Fin.elim0 (X 1) := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  rw [eq] at t
  exact F.appTy (F.appTy t (F.varTy Γ 0)) (F.varTy Γ 2)

theorem sub_number {n k} (σ : Fin n → Ty Fix.ops k) :
    substTy σ (number n) = number k := by
  unfold number
  simp only [F.subst_all,F.subst_arr]
  have e : substTy (F.liftSub σ) (X (Fin.last n)) = X (Fin.last k) := by
    change F.liftSub σ (Fin.last n) = _
    simp only [Parts.liftSub,addCases_one,snoc_last]; rfl
  rw [e]

private theorem select {m} {Γ : Env Fix.ops 2 m} {e} (h : F.Has Γ e (cell (X 0) (X 1)))
    (R : Ty Fix.ops 2) :
    F.Has Γ (tapp e R) ((number 2 ⇒ₜ ((X 1 ⇒ₜ X 0) ⇒ₜ X 0) ⇒ₜ (X 1 ⇒ₜ X 0 ⇒ₜ X 0) ⇒ₜ R) ⇒ₜ R) := by
  unfold cell binary ref at h
  have t := F.specialize h R
  simp only [F.subst_arr,sub_number] at t
  exact t

private theorem typed_read : HasType .readSTRef readAction := by
  unfold HasType readAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,backTy_ref,action_eq]
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy
  rw [← action_eq]
  refine F.appTy (select ?_ (action (X 0) (X 1))) ?_
  · apply F.varTy
  · apply F.lamTy; apply F.lamTy; apply F.lamTy
    rw [action_eq]; apply F.lamTy; apply F.lamTy
    apply F.appTy (A := X 1 ⇒ₜ X 0) <;> apply F.varTy

private theorem id_typed {m} {Γ : Env Fix.ops 2 m} : F.Has Γ idAt (unit 2) := by
  unfold unit WithFix.U
  rw [F.subst_all,F.subst_arr]
  apply F.tabsTy; apply F.lamTy
  have t := F.varTy (snoc (F.weaken Γ) (X 2)) (Fin.last m)
  rw [snoc_last] at t
  exact t

private theorem typed_write : HasType .writeSTRef writeAction := by
  unfold HasType writeAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,backTy_ref,backTy_unit,action_eq]
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy
  rw [← action_eq]
  refine F.appTy (select ?_ (action (X 0) (unit 2))) ?_
  · apply F.varTy
  · apply F.lamTy; apply F.lamTy; apply F.lamTy
    rw [action_eq]; apply F.lamTy; apply F.lamTy
    apply F.appTy (A := X 0)
    · apply F.appTy (A := X 1) <;> apply F.varTy
    · exact F.appTy (F.varTy _ 6) id_typed

private theorem operation_typed {m} (Γ : Env Fix.ops 2 m) {q : T} {C : Ty Fix.ops 2}
    (h : F.Has Fin.elim0 q (all (all C))) : F.Has Γ (operation q) C := by
  have t := F.subst_has WithFix.compat.ren WithFix.compat.sub h Γ
    (Fin.elim0 : Fin 0 → Ty Fix.ops 2) Fin.elim0 (fun i => nomatch i)
  have u := F.specialize (F.specialize t (X 0)) (X 1)
  have eq : snoc (snoc Fin.elim0 (X 0)) (X 1) = (tvar : Fin 2 → Ty Fix.ops 2) := by
    funext i; match i with | 0 | 1 => rfl
  rw [eq,F.subst_id] at u
  exact u

private theorem typed_modify : HasType .modifySTRef modifyAction := by
  have read := typed_read
  have write := typed_write
  have bind := typed_bind
  unfold HasType at read write bind
  unfold HasType modifyAction
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_st,backTy_ref,backTy_unit] at *
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy
  let Γ : Env Fix.ops 2 2 := snoc (snoc Fin.elim0 (cell (X 0) (X 1))) (X 1 ⇒ₜ X 1)
  have b := F.tappTy (operation_typed Γ bind) (unit 2)
  unfold Parts.inst at b
  simp only [F.subst_arr,sub_binary] at b
  refine F.appTy (F.appTy b (F.appTy (operation_typed Γ read) (F.varTy Γ 0))) ?_
  apply F.lamTy
  let Δ := snoc Γ (X 1)
  exact F.appTy (F.appTy (operation_typed Δ write) (F.varTy Δ 0))
    (F.appTy (F.varTy Δ 1) (F.varTy Δ 2))

theorem iter {n m} {Γ : Env Fix.ops n m} {e} (h : F.Has Γ e (number n))
    (R : Ty Fix.ops n) : F.Has Γ (tapp e R) ((R ⇒ₜ R) ⇒ₜ R ⇒ₜ R) := by
  have a := F.tappTy h R
  unfold Parts.inst at a
  simp only [F.subst_arr] at a
  have u : substTy (snoc tvar R) (X (Fin.last n)) = R := snoc_last tvar R
  rw [u] at a; exact a

/- `pred n f z = n (λg h. h (g f)) (λ_. z) (λu. u)` -/
def predecessor : Tm Fix.ops 0 2 :=
  lam (number 0) (tabs (lam (X 0 ⇒ₜ X 0) (lam (X 0)
    (tapp (var 2) ((X 0 ⇒ₜ X 0) ⇒ₜ X 0) ·ₐ
      lam ((X 0 ⇒ₜ X 0) ⇒ₜ X 0) (lam (X 0 ⇒ₜ X 0) (var 6 ·ₐ (var 5 ·ₐ var 3))) ·ₐ
      lam (X 0 ⇒ₜ X 0) (var 4) ·ₐ lam (X 0) (var 5)))))

private abbrev nums : Env Fix.ops 0 2 := snoc (snoc Fin.elim0 (number 0)) (number 0)

private theorem pred_typed : F.Has nums predecessor (number 0 ⇒ₜ number 0) := by
  apply F.lamTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy
  let Γ := snoc (snoc (F.weaken (snoc nums (number 0))) (X 0 ⇒ₜ X 0)) (X 0)
  have a : F.Has Γ (var 2) (renameTy Fin.castSucc (number 0)) := F.varTy Γ 2
  have eq : renameTy Fin.castSucc (number 0) = number 1 := by
    unfold number
    simp only [F.rename_all,F.rename_arr]; rfl
  rw [eq] at a
  let R : Ty Fix.ops 1 := (X 0 ⇒ₜ X 0) ⇒ₜ X 0
  refine F.appTy (A := X 0 ⇒ₜ X 0) (F.appTy (F.appTy (iter a R) ?_) ?_) ?_
  · apply F.lamTy; apply F.lamTy
    apply F.appTy (A := X 0)
    · apply F.varTy
    · apply F.appTy (A := X 0 ⇒ₜ X 0) <;> apply F.varTy
  · apply F.lamTy; apply F.varTy
  · apply F.lamTy; apply F.varTy

def atLeast (x y : Fin 2) : Tm Fix.ops 0 2 :=
  tapp (tapp (var x) (number 0) ·ₐ predecessor ·ₐ var y) boolean ·ₐ
    lam boolean (tabs (lam (X 0) (lam (X 0) (var 4)))) ·ₐ
    tabs (lam (X 0) (lam (X 0) (var 2)))

private theorem atLeast_typed (x y : Fin 2) : F.Has nums (atLeast x y) boolean := by
  have t (i : Fin 2) : F.Has nums (var i) (number 0) := by
    cases i using Fin.cases with
    | zero => exact F.varTy nums 0
    | succ j => obtain rfl : j = 0 := Subsingleton.elim _ _; exact F.varTy nums 1
  have d := F.appTy (F.appTy (iter (t x) (number 0)) pred_typed) (t y)
  refine F.appTy (F.appTy (iter d boolean) ?_) ?_
  · apply F.lamTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.varTy
  · apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.varTy

def equalNumber : T :=
  lam (number 0) (lam (number 0) (tapp (atLeast 0 1) boolean ·ₐ atLeast 1 0 ·ₐ
    tabs (lam (X 0) (lam (X 0) (var 3)))))

theorem equal_typed : F.Has Fin.elim0 equalNumber (number 0 ⇒ₜ number 0 ⇒ₜ boolean) := by
  have f := F.tappTy (atLeast_typed 0 1) boolean
  unfold Parts.inst at f
  simp only [F.subst_arr] at f
  apply F.lamTy; apply F.lamTy
  refine F.appTy (F.appTy f (atLeast_typed 1 0)) ?_
  change F.Has nums _ boolean
  apply F.tabsTy; apply F.lamTy; apply F.lamTy; apply F.varTy

def compareRefs : T :=
  tabs (tabs (lam (cell (X 0) (X 1)) (lam (cell (X 0) (X 1))
    (tapp (var 0) (B 2) ·ₐ fields (tapp (var 1) (B 2) ·ₐ
      fields (SystemF.subst Fin.elim0 Fin.elim0 equalNumber ·ₐ var 2 ·ₐ var 5))))))

private theorem typed_compare : HasType .eqSTRef compareRefs := by
  unfold HasType compareRefs
  simp only [ST.scheme,backTy_all,backTy_arr,backTy_var,backTy_ref,backTy_bool]
  apply F.tabsTy; apply F.tabsTy; apply F.lamTy; apply F.lamTy
  refine F.appTy (select ?_ (B 2)) ?_
  · apply F.varTy
  apply F.lamTy; apply F.lamTy; apply F.lamTy
  refine F.appTy (select ?_ (B 2)) ?_
  · apply F.varTy
  apply F.lamTy; apply F.lamTy; apply F.lamTy
  apply F.appTy (A := number 2)
  · apply F.appTy (A := number 2)
    · rw [← sub_number (n := 0) Fin.elim0,← F.subst_arr,← F.subst_arr]
      exact F.subst_has WithFix.compat.ren WithFix.compat.sub equal_typed _ _ _ (fun i => nomatch i)
    · apply F.varTy
  · apply F.varTy

def primitives (handler : {q : T // OK WithFix () q (backTy (ST.scheme .runST))}) : Primitives
  | .unitVal, _ => ⟨_,typed_unit⟩
  | .boolVal b, _ => ⟨_,typed_bool b⟩
  | .caseUnit, _ => ⟨_,typed_unitCase⟩
  | .caseBool, _ => ⟨_,typed_boolCase⟩
  | .pure, _ => ⟨_,typed_pure⟩
  | .bind, _ => ⟨_,typed_bind⟩
  | .runST, _ => handler
  | .newSTRef, _ => ⟨_,typed_new⟩
  | .readSTRef, _ => ⟨_,typed_read⟩
  | .writeSTRef, _ => ⟨_,typed_write⟩
  | .modifySTRef, _ => ⟨_,typed_modify⟩
  | .modifySTRef', h => False.elim (h rfl)
  | .eqSTRef, _ => ⟨_,typed_compare⟩

end Languages.SystemF.WithST.NoStrict
