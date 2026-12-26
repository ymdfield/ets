import Languages.SystemF.Backtranslation.Numbers

/-! Replay from §7. Each cell holds its allocation-time continuation. A table maps read positions
to store positions. During search, each store tries jumping to subsequent reads that use its
value. Candidates need not be enumerated in advance. Each component is a well-typed `WithFix`
term. -/
namespace Languages.SystemF.WithST.NoStrict
open ETS ETS.Binding
namespace Replay
private abbrev F := WithFix.parts
local infixr:65 " ⇒ₜ " => arr
local notation "X" => tvar (E := Fix.ops)
variable {n m : Nat} {Γ : Env Fix.ops n m} {A B : Ty Fix.ops n}

abbrev Code (Γ : Env Fix.ops n m) (A : Ty Fix.ops n) :=
  {e : Tm Fix.ops n m // F.Has Γ e A}

private def v (Γ : Env Fix.ops n m) (i : Fin m) : Code Γ (Γ i) := ⟨_,F.varTy Γ i⟩

-- When checking deep binders, avoid repeatedly unfolding the reverse induction of `Fin.lastCases`.
-- Compare indices just once per level. `push_eq` connects this to the typing rules.
private abbrev push {α : Type} (Γ : Fin m → α) (A : α) : Fin (m+1) → α :=
  fun i => if h : i.val < m then Γ ⟨i.val,h⟩ else A

private theorem push_eq {α : Type} (Γ : Fin m → α) (A : α) : push Γ A = snoc Γ A := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [push]
  | cast i => simp [push,i.isLt]

private def fn (A : Ty Fix.ops n) (b : Code (push Γ A) B) : Code Γ (A ⇒ₜ B) := by
  obtain ⟨e,t⟩ := b
  rw [push_eq] at t
  exact ⟨_,F.lamTy t⟩

private def call (f : Code Γ (A ⇒ₜ B)) (x : Code Γ A) : Code Γ B :=
  ⟨_,F.appTy f.property x.property⟩
local infixl:75 " •ₜ " => call

private def loop (f : Code Γ (A ⇒ₜ A)) : Code Γ A := by
  have t := F.tappTy (WithFix.fix_typed Γ) A
  unfold Parts.inst at t
  simp only [F.subst_arr] at t
  rw [show substTy (snoc tvar A) (X (Fin.last n)) = A from snoc_last _ _] at t
  exact ⟨_,F.appTy t f.property⟩

private def empty (Γ : Env Fix.ops n m) (A : Ty Fix.ops n) : Code Γ A :=
  loop (fn A ⟨_,by
    have h := F.varTy (snoc Γ A) (Fin.last m)
    rw [push_eq]
    rw [snoc_last] at h
    exact h⟩)

private def count (x : Code Γ (number n)) (A : Ty Fix.ops n) :
    Code Γ ((A ⇒ₜ A) ⇒ₜ A ⇒ₜ A) := ⟨_,iter x.property A⟩

private def zero (Γ : Env Fix.ops n m) : Code Γ (number n) := by
  let a : Ty Fix.ops (n+1) := X (Fin.last n)
  have h := F.varTy (snoc (snoc (F.weaken Γ) (a ⇒ₜ a)) a) (Fin.last (m+1))
  rw [snoc_last] at h
  exact ⟨_,F.tabsTy (F.lamTy (F.lamTy h))⟩

private def succFn (Γ : Env Fix.ops n m) : Code Γ (number n ⇒ₜ number n) := by
  let a : Ty Fix.ops (n+1) := X (Fin.last n)
  let Δ := snoc (snoc (F.weaken (snoc Γ (number n))) (a ⇒ₜ a)) a
  have t := F.varTy Δ (Fin.last m).castSucc.castSucc
  have f := F.varTy Δ (Fin.last (m+1)).castSucc
  have x := F.varTy Δ (Fin.last (m+2))
  simp only [Δ,snoc_castSucc,snoc_last,Parts.weaken] at t f x
  have eq : renameTy Fin.castSucc (number n) = number (n+1) := by
    unfold number
    simp only [F.rename_all,F.rename_arr]
    have l : renameTy (Parts.liftRen (Fin.castSucc : Fin n → Fin (n+1))) (X (Fin.last n)) =
        X (Fin.last (n+1)) := by
      change X (Parts.liftRen _ _) = _
      simp only [Parts.liftRen,addCases_one,snoc_last]; rfl
    rw [l]
  rw [eq] at t
  exact ⟨_,F.lamTy (F.tabsTy (F.lamTy (F.lamTy (F.appTy f (F.appTy (F.appTy (iter t a) f) x)))))⟩

private def branch (x y : Code Γ (number n)) (p q : Code Γ A) : Code Γ A := by
  have eq := F.subst_has WithFix.compat.ren WithFix.compat.sub equal_typed Γ
    Fin.elim0 Fin.elim0 (fun i => nomatch i)
  simp only [F.subst_arr,sub_number] at eq
  have b := F.specialize (F.appTy (F.appTy eq x.property) y.property) A
  simp only [F.subst_arr] at b
  exact ⟨_,F.appTy (F.appTy b p.property) q.property⟩

local notation "N" => number 2
local notation "MapN" => (N ⇒ₜ N)
local notation "a" => (X 0 : Ty Fix.ops 2)
local notation "b" => (X 1 : Ty Fix.ops 2)

-- History, search ID bound, target position, search ID, failure continuation.
private abbrev Rest := MapN ⇒ₜ N ⇒ₜ N ⇒ₜ N ⇒ₜ a ⇒ₜ a
-- Next operation position, next address, last store position per address.
private abbrev state (T : Ty Fix.ops n) :=
  let C := number n
  C ⇒ₜ C ⇒ₜ (C ⇒ₜ C) ⇒ₜ (C ⇒ₜ C) ⇒ₜ C ⇒ₜ C ⇒ₜ C ⇒ₜ T ⇒ₜ T
private abbrev D := state a
private abbrev Put := b ⇒ₜ N ⇒ₜ a
private abbrev Get := (b ⇒ₜ D) ⇒ₜ N ⇒ₜ MapN ⇒ₜ N ⇒ₜ a
private abbrev Start := N ⇒ₜ Put ⇒ₜ Get ⇒ₜ Rest

private def insert {T : Ty Fix.ops n} (q : Code Fin.elim0 T) (Γ : Env Fix.ops n m) :
    Code Γ T := by
  have t := F.subst_has WithFix.compat.ren WithFix.compat.sub q.property Γ
    tvar Fin.elim0 (fun i => nomatch i)
  rw [F.subst_id] at t
  exact ⟨_,t⟩

private def update : Code Fin.elim0 (MapN ⇒ₜ N ⇒ₜ N ⇒ₜ MapN) :=
  let Δ := push (push (push (push Fin.elim0 MapN) N) N) N
  fn MapN (fn N (fn N (fn N
    (branch (v Δ 1) (v Δ 3) (v Δ 2) (v Δ 0 •ₜ v Δ 3)))))

/-- `find start history n target put get` resumes immediately after allocation with a fresh ID. -/
private def find : Code Fin.elim0 (Start ⇒ₜ MapN ⇒ₜ N ⇒ₜ N ⇒ₜ Put ⇒ₜ Get ⇒ₜ a) :=
  let Δ := push (push (push (push (push (push Fin.elim0 Start) MapN) N) N) Put) Get
  let fresh := succFn Δ •ₜ v Δ 2
  fn Start (fn MapN (fn N (fn N (fn Put (fn Get
    (v Δ 0 •ₜ fresh •ₜ v Δ 4 •ₜ v Δ 5 •ₜ v Δ 1 •ₜ fresh •ₜ v Δ 3 •ₜ fresh •ₜ empty Δ a))))))

/-- Normally `store j value start next` proceeds to `next`. During search, try passing the value
to each read with `r < target` and `history r = j`, moving to the next candidate on failure. -/
private def store : Code Fin.elim0 (N ⇒ₜ b ⇒ₜ Start ⇒ₜ Rest ⇒ₜ Rest) :=
  let Δ := push (push (push (push (push (push (push (push (push
    Fin.elim0 N) b) Start) Rest) MapN) N) N) N) a
  let R := N ⇒ₜ a
  let Θ := push (push Δ R) N
  let Ξ := push (push (push (push Θ (b ⇒ₜ D)) N) MapN) N
  let get : Code Θ Get := fn (b ⇒ₜ D) (fn N (fn MapN (fn N
    (v Ξ 11 •ₜ v Ξ 1 •ₜ (succFn Ξ •ₜ v Ξ 10) •ₜ v Ξ 12 •ₜ v Ξ 13 •ₜ v Ξ 4 •ₜ v Ξ 14
      •ₜ v Ξ 6 •ₜ v Ξ 7 •ₜ (v Ξ 9 •ₜ (succFn Ξ •ₜ v Ξ 10))))))
  let step : Code Δ (R ⇒ₜ R) := fn R (fn N
    (branch (v Θ 4 •ₜ v Θ 10) (v Θ 0)
      (insert find Θ •ₜ v Θ 2 •ₜ v Θ 4 •ₜ v Θ 5 •ₜ v Θ 10 •ₜ empty Θ Put •ₜ get)
      (v Θ 9 •ₜ (succFn Θ •ₜ v Θ 10))))
  let Ω := push Δ N
  let done : Code Δ R := fn N (v Ω 3 •ₜ v Ω 4 •ₜ v Ω 5 •ₜ v Ω 6 •ₜ v Ω 7 •ₜ v Ω 8)
  fn N (fn b (fn Start (fn Rest (fn MapN (fn N (fn N (fn N (fn a
    (count (v Δ 6) R •ₜ step •ₜ done •ₜ zero Δ)))))))))

-- Receive the execution state after j,addr,x,start,mark,put,get,f.
private def read : Code Fin.elim0 (N ⇒ₜ N ⇒ₜ b ⇒ₜ Start ⇒ₜ N ⇒ₜ Put ⇒ₜ Get ⇒ₜ (b ⇒ₜ D) ⇒ₜ D) :=
  let Δ := push (push (push (push (push (push (push (push
    Fin.elim0 N) N) b) Start) N) Put) Get) (b ⇒ₜ D)
  let Γ := push (push (push (push (push (push (push (push Δ N) N) MapN) MapN) N) N) N) a
  let src := v Γ 10 •ₜ v Γ 1
  let atTarget := branch (v Γ 4) (v Γ 14)
    (v Γ 6 •ₜ v Γ 7 •ₜ v Γ 9 •ₜ v Γ 10 •ₜ v Γ 12) (v Γ 15)
  let Θ := push (push Γ b) N
  let hist := insert update Θ •ₜ v Θ 11 •ₜ v Θ 8 •ₜ (v Θ 10 •ₜ v Θ 1)
  let put : Code Γ Put := fn b (fn N
    (v Θ 7 •ₜ v Θ 16 •ₜ (succFn Θ •ₜ v Θ 8) •ₜ v Θ 9 •ₜ v Θ 10
      •ₜ hist •ₜ v Θ 17 •ₜ v Θ 13 •ₜ v Θ 14 •ₜ v Θ 15))
  let next := branch src (v Γ 0) (put •ₜ v Γ 2 •ₜ v Γ 12)
    (insert find Γ •ₜ v Γ 3 •ₜ v Γ 11 •ₜ v Γ 12 •ₜ src •ₜ put •ₜ empty Γ Get)
  fn N (fn N (fn b (fn Start (fn N (fn Put (fn Get (fn (b ⇒ₜ D)
    (fn N (fn N (fn MapN (fn MapN (fn N (fn N (fn N (fn a
      (branch (v Γ 8) (v Γ 13) atTarget next))))))))))))))))

private def write : Code Fin.elim0 (N ⇒ₜ Start ⇒ₜ N ⇒ₜ Put ⇒ₜ b ⇒ₜ D ⇒ₜ D) :=
  let Δ := push (push (push (push (push (push Fin.elim0 N) Start) N) Put) b) D
  let Γ := push (push (push (push (push (push (push (push Δ N) N) MapN) MapN) N) N) N) a
  let atTarget := branch (v Γ 2) (v Γ 12) (v Γ 3 •ₜ v Γ 4 •ₜ v Γ 10) (v Γ 13)
  let table := insert update Γ •ₜ v Γ 8 •ₜ v Γ 0 •ₜ v Γ 6
  let next := v Γ 5 •ₜ (succFn Γ •ₜ v Γ 6) •ₜ v Γ 7 •ₜ table
  let save := insert store Γ •ₜ v Γ 6 •ₜ v Γ 4 •ₜ v Γ 1 •ₜ next
    •ₜ v Γ 9 •ₜ v Γ 10 •ₜ v Γ 11 •ₜ v Γ 12 •ₜ v Γ 13
  fn N (fn Start (fn N (fn Put (fn b (fn D
    (fn N (fn N (fn MapN (fn MapN (fn N (fn N (fn N (fn a
      (branch (v Γ 6) (v Γ 11) atTarget save))))))))))))))

private abbrev Cell := binary ref D b
private def pack : Code Fin.elim0 (N ⇒ₜ ((b ⇒ₜ D) ⇒ₜ D) ⇒ₜ (b ⇒ₜ D ⇒ₜ D) ⇒ₜ Cell) := by
  let d := a
  let R := (b ⇒ₜ d) ⇒ₜ d
  let W := b ⇒ₜ d ⇒ₜ d
  let Γ := push (push (push Fin.elim0 N) R) W
  let C : Ty Fix.ops 3 := number 3 ⇒ₜ ((X 1 ⇒ₜ X 0) ⇒ₜ X 0) ⇒ₜ (X 1 ⇒ₜ X 0 ⇒ₜ X 0) ⇒ₜ X 2
  let Δ := push (F.weaken Γ) C
  have t : Code Γ ref := by
    have e : renameTy Fin.castSucc N = number 3 := by
      unfold number; simp only [F.rename_all,F.rename_arr]; rfl
    have id₀ : Code Δ (number 3) := ⟨var 0,by rw [← e]; exact F.varTy Δ 0⟩
    have r : Code Δ ((X 1 ⇒ₜ X 0) ⇒ₜ X 0) := ⟨var 1,by
      have h : F.Has Δ (var 1) (renameTy Fin.castSucc R) := F.varTy Δ 1
      simp only [R,F.rename_arr] at h
      exact h⟩
    have w : Code Δ (X 1 ⇒ₜ X 0 ⇒ₜ X 0) := ⟨var 2,by
      have h : F.Has Δ (var 2) (renameTy Fin.castSucc W) := F.varTy Δ 2
      simp only [W,F.rename_arr] at h
      exact h⟩
    exact ⟨_,F.tabsTy (fn C (v Δ 3 •ₜ id₀ •ₜ r •ₜ w)).property⟩
  have q := fn N (fn R (fn W t))
  have h := F.subst_has WithFix.compat.ren WithFix.compat.sub q.property Fin.elim0
    (snoc (snoc Fin.elim0 D) b) Fin.elim0 (fun i => nomatch i)
  simp only [R,W,F.subst_arr,sub_number] at h
  exact ⟨_,h⟩

private def restart : Code Fin.elim0 (b ⇒ₜ (Cell ⇒ₜ D) ⇒ₜ N ⇒ₜ N ⇒ₜ MapN ⇒ₜ Start) :=
  let Γ := push (push (push (push (push Fin.elim0 b) (Cell ⇒ₜ D)) N) N) MapN
  let Δ := push (push (push (push Γ Start) N) Put) Get
  let rd := insert read Δ •ₜ v Δ 2 •ₜ v Δ 3 •ₜ v Δ 0 •ₜ v Δ 5 •ₜ v Δ 6 •ₜ v Δ 7 •ₜ v Δ 8
  let wr := insert write Δ •ₜ v Δ 3 •ₜ v Δ 5 •ₜ v Δ 6 •ₜ v Δ 7
  let cell := insert pack Δ •ₜ v Δ 3 •ₜ rd •ₜ wr
  let table := insert update Δ •ₜ v Δ 4 •ₜ v Δ 3 •ₜ v Δ 2
  fn b (fn (Cell ⇒ₜ D) (fn N (fn N (fn MapN
    (loop (fn Start (fn N (fn Put (fn Get
      (v Δ 1 •ₜ cell •ₜ (succFn Δ •ₜ v Δ 2) •ₜ (succFn Δ •ₜ v Δ 3) •ₜ table))))))))))

private def allocate : Code Fin.elim0 (b ⇒ₜ (Cell ⇒ₜ D) ⇒ₜ D) :=
  let Γ := push (push (push (push (push Fin.elim0 b) (Cell ⇒ₜ D)) N) N) MapN
  let start := insert restart Γ •ₜ v Γ 0 •ₜ v Γ 1 •ₜ v Γ 2 •ₜ v Γ 3 •ₜ v Γ 4
  let next := start •ₜ zero Γ •ₜ empty Γ Put •ₜ empty Γ Get
  fn b (fn (Cell ⇒ₜ D) (fn N (fn N (fn MapN
    (insert store Γ •ₜ v Γ 2 •ₜ v Γ 0 •ₜ start •ₜ next)))))

local notation "out" => (X 0 : Ty Fix.ops 1)
local notation "S" => state out
local notation "num" => number 1
local notation "table" => (num ⇒ₜ num)

private def allocator : Code Fin.elim0 (substTy (fun _ => S) alloc) := by
  let σ : Fin 1 → Ty Fix.ops 1 := fun _ => S
  have eq : F.liftSub σ = snoc (snoc Fin.elim0 D) b := by
    have h : renameTy Fin.castSucc (number 1) = number 2 := by
      unfold number; simp only [F.rename_all,F.rename_arr]; rfl
    funext i
    cases i using Fin.lastCases with
    | last => simp only [Parts.liftSub,addCases_one,snoc_last]; rfl
    | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [Parts.liftSub,addCases_one,snoc_castSucc,σ,state,F.rename_arr,h]
      rfl
  refine ⟨tabs (insert allocate (F.weaken (Fin.elim0 : Env Fix.ops 1 0))).val,?_⟩
  change F.Has Fin.elim0 _ (substTy σ alloc)
  unfold alloc
  simp only [F.subst_all,eq,F.subst_arr]
  exact F.tabsTy (insert allocate _).property

private def finish : Code Fin.elim0 (out ⇒ₜ S) :=
  let Γ := push (push (push (push (push (push (push (push (push
    Fin.elim0 out) num) num) table) table) num) num) num) out
  fn out (fn num (fn num (fn table (fn table (fn num (fn num (fn num (fn out
    (branch (v Γ 6) (zero Γ) (v Γ 0) (v Γ 8))))))))))

private def execute : Code Fin.elim0 (all (binary act (X 1) (X 0)) ⇒ₜ out) := by
  let P : Ty Fix.ops 1 := all (binary act (X 1) (X 0))
  let Γ := push Fin.elim0 P
  have p : Code Γ (substTy (fun _ => S) alloc ⇒ₜ (out ⇒ₜ S) ⇒ₜ S) := by
    have t := F.tappTy (C := binary act (X 1) (X 0)) (v Γ 0).property S
    unfold Parts.inst at t
    rw [sub_binary] at t
    unfold binary act at t
    simp only [F.subst_arr,F.subst_subst] at t
    exact ⟨_,t⟩
  let z := zero Γ
  let nil : Code Γ table := fn num (zero _)
  exact fn P (p •ₜ insert allocator Γ •ₜ insert finish Γ •ₜ (succFn Γ •ₜ z) •ₜ z
    •ₜ nil •ₜ nil •ₜ z •ₜ z •ₜ z •ₜ empty Γ out)

end Replay

/-- Translation of `runST`. Operation numbers start at 1 and addresses at 0. -/
def handler : {q : Closed Fix.ops // OK WithFix () q (backTy (ST.scheme .runST))} :=
  ⟨_,WithFix.parts.tabsTy (Replay.insert Replay.execute _).property⟩

def translation : Primitives := primitives handler

namespace Replay
open ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "L" => Untyped.lam
local notation "V" => Untyped.var (E := target)
local notation "cl" => Untyped.subst
variable {n m : Nat} {Γ : Env Fix.ops n m} {A B : Ty Fix.ops n}

private def eval (σ : Fin m → Expr) (q : Code Γ A) := cl σ (WithFix.erase q.val)

private theorem apply_fn (σ : Fin m → Expr) (q : Code (push Γ A) B) (x : Expr) :
    More (eval σ (fn A q) ◃ x) (eval (push σ x) q) := by
  unfold eval
  rw [push_eq σ]
  exact beta σ (WithFix.erase q.val) x

private theorem eval_call (σ : Fin m → Expr) (f : Code Γ (arr A B)) (x : Code Γ A) :
    eval σ (call f x) = eval σ f ◃ eval σ x :=
  subst_app σ (WithFix.erase f.val) (WithFix.erase x.val)

private theorem eval_v (σ : Fin m → Expr) (i : Fin m) : eval σ (v Γ i) = σ i := rfl

private theorem eval_insert (σ : Fin m → Expr) (q : Code Fin.elim0 A) :
    eval σ (insert q Γ) = eval Fin.elim0 q := by
  change cl σ (WithFix.erase (SystemF.subst tvar Fin.elim0 q.val : Tm Fix.ops n m)) = _
  rw [WithFix.erase_closed,sub_lift]; rfl

def choose (i j yes no : Expr) := WithFix.erase equalNumber ◃ i ◃ j ◃ yes ◃ no

private theorem eval_branch (σ : Fin m → Expr) (x y : Code Γ (number n)) (p q : Code Γ A) :
    eval σ (branch x y p q) = choose (eval σ x) (eval σ y) (eval σ p) (eval σ q) := by
  simp only [eval,branch,WithFix.erase_app,WithFix.erase_tapp,subst_app,
    WithFix.erase_closed,sub_lift,lift_zero,choose]

def replace := eval Fin.elim0 update

private def apps (q : Expr) (xs : List Expr) := xs.foldl Untyped.app q

private theorem consume (σ : Fin m → Expr) (q : Code (push Γ A) B) (x : Expr)
    (xs : List Expr) {y} (h : Head (apps (eval (push σ x) q) xs) y) :
    Head (apps (eval σ (fn A q)) (x :: xs)) y := by
  suffices ∀ {a b : Expr}, Head a b → Head (apps a xs) (apps b xs) from
    (this (apply_fn σ q x).steps).trans h
  clear h
  induction xs with
  | nil => exact fun e => e
  | cons x _ ih => exact fun e => ih (arg e x)

theorem replace_spec (f i x j : Expr) :
    Head (replace ◃ f ◃ i ◃ x ◃ j) (choose i j x (f ◃ j)) := by
  change Head (apps replace [f,i,x,j]) _
  unfold replace update
  iterate 4 apply consume
  simp only [apps,List.foldl_nil,eval_branch,eval_call,eval_v]
  exact .refl

def z : Expr := L (L (V 1))
def inc : Expr := L (L (L (V 1 ◃ (V 0 ◃ V 1 ◃ V 2))))

private theorem sub_var {k} (σ : Fin m → ST.Erased.Term k) (i : Fin m) : cl σ (V i) = σ i := rfl

private theorem eval_zero (σ : Fin m → Expr) :
    eval σ (zero Γ) = z := by
  simp only [eval,zero,WithFix.erase_tabs,WithFix.erase_lam,WithFix.erase_var,Untyped.subst_lam,sub_var,
    Untyped.liftSub,addCases_one,snoc_last]
  rfl

private theorem eval_succ (σ : Fin m → Expr) :
    eval σ (succFn Γ) = inc := by
  simp only [eval,succFn,WithFix.erase_tabs,WithFix.erase_lam,WithFix.erase_app,
    WithFix.erase_tapp,WithFix.erase_var,
    Untyped.subst_lam,subst_app,sub_var,Untyped.liftSub,
    addCases_one,snoc_last,snoc_castSucc]
  rfl

theorem numeral_zero : Numeral 0 z := by
  intro P f x back base _
  have h := beta₂ (m := 0) Fin.elim0 (V 1) f x
  change More (lift 0 z ◃ f ◃ x) x at h
  rw [lift_zero] at h
  exact back h.steps base

theorem numeral_succ {i u} (e : Numeral i u) : Numeral (i+1) (inc ◃ u) := by
  intro P f x back base step
  have h := beta₃ (m := 0) Fin.elim0 (V 1 ◃ (V 0 ◃ V 1 ◃ V 2)) u f x
  change More (lift 0 inc ◃ u ◃ f ◃ x) _ at h
  rw [lift_zero,subst_app,subst_app,subst_app] at h
  exact back h.steps (step (e P f x back base step))

def done := eval Fin.elim0 finish

theorem done_spec (x j i last history n t u fail : Expr) :
    Head (done ◃ x ◃ j ◃ i ◃ last ◃ history ◃ n ◃ t ◃ u ◃ fail)
      (choose t z x fail) := by
  change Head (apps done [x,j,i,last,history,n,t,u,fail]) _
  unfold done finish
  iterate 9 apply consume
  simp only [apps,List.foldl_nil,eval_branch,eval_zero,eval_v]
  exact .refl

def unused : Expr := Fix.erased ◃ L (V 0)

private theorem eval_loop (σ : Fin m → Expr) (q : Code Γ (arr A A)) :
    eval σ (loop q) = Fix.erased ◃ eval σ q := by
  change cl σ (Fix.erased ◃ WithFix.erase q.val) = _
  rw [subst_app,sub_fix]; rfl

private theorem eval_empty (σ : Fin m → Expr) :
    eval σ (empty Γ A) = unused := by
  unfold empty
  rw [eval_loop]
  have e : WithFix.erase (lam A (var (Fin.last m))) = L (V (Fin.last m)) := rfl
  change Fix.erased ◃ cl σ (WithFix.erase (lam A (var (Fin.last m)))) = _
  simp only [e,Untyped.subst_lam,sub_var,Untyped.liftSub,addCases_one,snoc_last]
  rfl

def search := eval Fin.elim0 find
def save := eval Fin.elim0 store
def reader := eval Fin.elim0 read
def writer := eval Fin.elim0 write
def triple := eval Fin.elim0 pack
def start := eval Fin.elim0 restart
def newCell := eval Fin.elim0 allocate

theorem search_spec (k history n t put get : Expr) :
    Head (search ◃ k ◃ history ◃ n ◃ t ◃ put ◃ get)
      (k ◃ (inc ◃ n) ◃ put ◃ get ◃ history ◃ (inc ◃ n) ◃ t ◃ (inc ◃ n) ◃ unused) := by
  change Head (apps search [k,history,n,t,put,get]) _
  unfold search find
  iterate 6 apply consume
  simp only [apps,List.foldl_nil,eval_call,eval_v,eval_succ,eval_empty]
  exact .refl

theorem newCell_spec (x k j i last : Expr) :
    let s := start ◃ x ◃ k ◃ j ◃ i ◃ last
    Head (newCell ◃ x ◃ k ◃ j ◃ i ◃ last)
      (save ◃ j ◃ x ◃ s ◃ (s ◃ z ◃ unused ◃ unused)) := by
  change Head (apps newCell [x,k,j,i,last]) _
  unfold newCell allocate
  iterate 5 apply consume
  simp only [apps,List.foldl_nil,eval_call,eval_v,eval_insert,eval_zero,eval_empty]
  exact .refl

theorem writer_spec (addr s mark put x next j i last history n t u fail : Expr) :
    Head (writer ◃ addr ◃ s ◃ mark ◃ put ◃ x ◃ next ◃ j ◃ i ◃ last ◃ history ◃ n ◃ t ◃ u ◃ fail)
      (choose j t (choose mark u (put ◃ x ◃ n) fail)
        (save ◃ j ◃ x ◃ s ◃ (next ◃ (inc ◃ j) ◃ i ◃ (replace ◃ last ◃ addr ◃ j))
          ◃ history ◃ n ◃ t ◃ u ◃ fail)) := by
  change Head (apps writer [addr,s,mark,put,x,next,j,i,last,history,n,t,u,fail]) _
  unfold writer write
  iterate 14 apply consume
  simp only [apps,List.foldl_nil,eval_branch,eval_call,eval_v,eval_insert,eval_succ]
  exact .refl

theorem reader_spec (birth addr init s mark put get k j i last history n t u fail : Expr) :
    ∃ resume : Expr,
      Head (reader ◃ birth ◃ addr ◃ init ◃ s ◃ mark ◃ put ◃ get ◃ k
        ◃ j ◃ i ◃ last ◃ history ◃ n ◃ t ◃ u ◃ fail)
        (choose j t (choose mark u (get ◃ k ◃ i ◃ last ◃ n) fail)
          (choose (last ◃ addr) birth (resume ◃ init ◃ n)
            (search ◃ s ◃ history ◃ n ◃ (last ◃ addr) ◃ resume ◃ unused))) ∧
      ∀ x n', More (resume ◃ x ◃ n')
        (k ◃ x ◃ (inc ◃ j) ◃ i ◃ last ◃ (replace ◃ history ◃ j ◃ (last ◃ addr))
          ◃ n' ◃ t ◃ u ◃ fail) := by
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    change Head (apps reader [birth,addr,init,s,mark,put,get,k,j,i,last,history,n,t,u,fail]) _
    unfold reader read
    iterate 16 apply consume
    simp only [apps,List.foldl_nil,eval_branch,eval_call,eval_v,eval_insert,eval_empty]
    exact .refl
  intro x n'
  refine ((apply_fn _ _ x).arg n').after ?_
  refine (apply_fn _ _ n').steps.trans ?_
  simp only [eval_call,eval_v,eval_succ,eval_insert]
  exact .refl

private theorem eval_count (σ : Fin m → Expr) (x : Code Γ (number n)) (A : Ty Fix.ops n) :
    eval σ (count x A) = eval σ x := rfl

theorem save_spec (j x s next history n t u fail : Expr) :
    ∃ step base : Expr,
      Head (save ◃ j ◃ x ◃ s ◃ next ◃ history ◃ n ◃ t ◃ u ◃ fail)
        (t ◃ step ◃ base ◃ z) ∧
      (∀ r, More (base ◃ r) (next ◃ history ◃ n ◃ t ◃ u ◃ fail)) ∧
      ∀ rest r, ∃ resume : Expr,
        Head (step ◃ rest ◃ r)
          (choose (history ◃ r) j (search ◃ s ◃ history ◃ n ◃ r ◃ unused ◃ resume)
            (rest ◃ (inc ◃ r))) ∧
        ∀ k i last n', Head (resume ◃ k ◃ i ◃ last ◃ n')
          (k ◃ x ◃ (inc ◃ r) ◃ i ◃ last ◃ history ◃ n' ◃ t ◃ u ◃ (rest ◃ (inc ◃ r))) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  case refine_3 =>
    change Head (apps save [j,x,s,next,history,n,t,u,fail]) _
    unfold save store
    iterate 9 apply consume
    simp only [apps,List.foldl_nil,eval_call,eval_count,eval_v,eval_zero]
    exact .refl
  · intro r
    refine (apply_fn _ _ r).after ?_
    simp only [eval_call,eval_v]
    exact .refl
  intro rest r
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    refine (arg (apply_fn _ _ rest).steps r).trans ?_
    refine (apply_fn _ _ r).steps.trans ?_
    simp only [eval_branch,eval_call,eval_v,eval_insert,eval_succ,eval_empty]
    exact .refl
  intro k i last n'
  change Head (apps _ [k,i,last,n']) _
  iterate 4 apply consume
  simp only [apps,List.foldl_nil,eval_call,eval_v,eval_succ]
  exact .refl

theorem start_spec (x k j i last : Expr) :
    ∃ self, Head (start ◃ x ◃ k ◃ j ◃ i ◃ last) self ∧
      ∀ mark put get, Head (self ◃ mark ◃ put ◃ get)
        (k ◃ (triple ◃ i ◃ (reader ◃ j ◃ i ◃ x ◃ self ◃ mark ◃ put ◃ get)
          ◃ (writer ◃ i ◃ self ◃ mark ◃ put))
          ◃ (inc ◃ j) ◃ (inc ◃ i) ◃ (replace ◃ last ◃ i ◃ j)) := by
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    change Head (apps start [x,k,j,i,last]) _
    unfold start restart
    iterate 5 apply consume
    simp only [apps,List.foldl_nil,eval_loop]
    exact .refl
  intro mark put get
  have s (f : Expr) : Head (Fix.erased ◃ f) (f ◃ (Fix.erased ◃ f)) :=
    .cons (.root (.inl (.embed (i := ()) (.inr (.unfoldFix _ _))))) .refl
  refine (arg (arg (arg (s _) mark) put) get).trans ?_
  change Head (apps _ [_,mark,put,get]) _
  iterate 4 apply consume
  simp only [apps,List.foldl_nil,eval_call,eval_v,eval_insert,eval_succ]
  exact .refl

theorem triple_spec (i rd wr : Expr) : Fields (triple ◃ i ◃ rd ◃ wr) i rd wr := by
  have eq : triple = L (L (L (L (V 3 ◃ V 0 ◃ V 1 ◃ V 2)))) := by
    unfold triple eval
    rw [show (cl (Fin.elim0 : Fin 0 → Expr) (WithFix.erase pack.val)) =
      WithFix.erase pack.val from lift_zero _]
    simp only [pack,WithFix.erase_closed,lift_zero,fn,v,call,WithFix.erase_lam,
      WithFix.erase_tabs,WithFix.erase_app,WithFix.erase_var]
  intro c
  rw [eq,← lift_zero (L (L (L (L (V 3 ◃ V 0 ◃ V 1 ◃ V 2)))))]
  refine (arg (beta₃ Fin.elim0 (L (V 3 ◃ V 0 ◃ V 1 ◃ V 2)) i rd wr).steps c).trans ?_
  refine (beta _ (V 3 ◃ V 0 ◃ V 1 ◃ V 2) c).steps.trans ?_
  rw [subst_app,subst_app,subst_app]
  exact .refl

private theorem allocator_eq : eval Fin.elim0 allocator = newCell := by
  have h : eval (Γ := F.weaken (Fin.elim0 : Env Fix.ops 1 0)) Fin.elim0 (insert allocate _) =
      newCell := eval_insert _ _
  exact h

private theorem closed_tabs {A : Ty Fix.ops 1} (q : Code Fin.elim0 A)
    (Γ : Env Fix.ops 1 0) :
    WithFix.erase (tabs (insert q Γ).val) = eval Fin.elim0 q := by
  simp only [WithFix.erase_tabs,insert,WithFix.erase_closed]
  rfl

private theorem handler_eq : WithFix.erase handler.val = eval Fin.elim0 execute :=
  closed_tabs execute (F.weaken Fin.elim0)

theorem handler_spec (p : Expr) :
    ∃ nil : Expr, More (WithFix.erase handler.val ◃ p)
      (p ◃ newCell ◃ done ◃ (inc ◃ z) ◃ z ◃ nil ◃ nil ◃ z ◃ z ◃ z ◃ unused) ∧
      ∀ i, Head (nil ◃ i) z := by
  rw [handler_eq]
  refine ⟨?_,?_,?_⟩
  case refine_2 =>
    unfold execute
    refine (apply_fn _ _ p).after ?_
    simp only [eval_call,eval_insert,allocator_eq,eval_succ,eval_zero,eval_empty]
    exact .refl
  intro i
  refine (apply_fn _ _ i).steps.trans ?_
  rw [eval_zero]
  exact .refl

end Replay

end Languages.SystemF.WithST.NoStrict
