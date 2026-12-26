import Languages.SystemF.Safety.Value

/-! 定理1の有限実行への接続。型消去の後では、同じ消去結果を与える
注釈付き項のうち一つについて、型の付く次の項を構成すればよい。 -/
namespace Languages.SystemF.WithST
open ETS ETS.Binding ST.Erased

/-- `.start` は公開項と任意の型付き途中構成を受け付けるため、`.eval` と
同じ範囲の途中構成で健全性を要求する。 -/
theorem eval_soundness_iff : Soundness WithST ↔ SoundnessAt WithST .eval := by
  refine ⟨fun h => ?_,soundness_of_eval⟩
  obtain ⟨prog,pres⟩ := (ETS.soundness_iff WithST .start).mp h
  apply (ETS.soundness_iff WithST .eval).mpr
  constructor
  · rintro ⟨n,e⟩ A t
    cases hv : Demand.value e with
    | true => exact .inl (Demand.value_final hv)
    | false =>
      rcases prog (.inr (n,e)) A t with v | ⟨y,s⟩
      · cases v with
        | apply r ps =>
          rcases r with ⟨⟨⟨⟩,_⟩,⟨_,eq⟩⟩ | ⟨_,⟨eq⟩⟩ | bad
          · cases eq
          · cases eq
            exact Bool.noConfusion (hv.symm.trans (Demand.final_value (ps (0 : Fin 1))))
          · exact False.elim bad.down
      · obtain ⟨d,u,_⟩ := Demand.invert (i := .eval) (j := .start) (x := (n,e))
          (.inr .executing) (Demand.tick_of_step s) hv
        exact .inr ⟨d,u.step⟩
  · intro x y A t step
    exact pres (.inr x) (.inr y) A t (.under (D := WithST.dyn) (i := .eval)
      (c := x) (d := y) (.inr .executing) step)

/-- 公開項の消去後からの有限列に制限すると、系6.4 の進行性が得られる。 -/
theorem erasureSafety_of_soundness (h : Soundness WithST) : ErasureSafety := by
  intro e A t z steps
  exact (eval_soundness_iff.mp h _ z A (compile_ok t) steps).2

/-- 型保存と進行性を同時に示すための一歩の条件。`issued_step` が領域番号の
上界を保ち、`step_unique` が構成した遷移先と任意の遷移先の一致を保証する。 -/
theorem soundness_iff : Soundness WithST ↔
    ∀ (n : Nat) (e : Closed WithST.ops) (A : Ty WithST.source 0),
      Derives WithST.staticRules (.annotated (.has Fin.elim0 e (Signature.extendRight ST.Runtime.ops A))) →
      issued n (erase e) →
      WithST.dyn.Final .eval (n,erase e) ∨
        ∃ k t, WithST.dyn.Step .eval (n,erase e) (k,erase t) ∧
          Derives WithST.staticRules (.annotated (.has Fin.elim0 t (Signature.extendRight ST.Runtime.ops A))) := by
  refine (eval_soundness_iff.trans (ETS.soundness_iff WithST .eval)).trans ?_
  constructor
  · rintro ⟨prog,pres⟩ n e A ty bound
    have ok : OK WithST .eval (n,erase e) A := eval_ok.mpr ⟨bound,e,rfl,ty⟩
    rcases prog _ _ ok with v | ⟨⟨k,d⟩,step⟩
    · exact .inl v
    · obtain ⟨_,t,rfl,ty'⟩ := eval_ok.mp (pres _ _ _ ok step)
      exact .inr ⟨k,t,step,ty'⟩
  · intro next
    constructor
    · rintro ⟨n,x⟩ A ok
      obtain ⟨bound,e,rfl,ty⟩ := eval_ok.mp ok
      rcases next n e A ty bound with v | ⟨k,t,step,_⟩
      · exact .inl v
      · exact .inr ⟨_,step⟩
    · rintro ⟨n,x⟩ y A ok step
      obtain ⟨bound,e,rfl,ty⟩ := eval_ok.mp ok
      rcases next n e A ty bound with v | ⟨k,t,s,ty'⟩
      · exact False.elim (Demand.halt_of_ready (i := .eval) (x := (n,erase e))
          (Demand.final_value v) ⟨y,step⟩)
      · cases step_unique step s
        exact eval_ok.mpr ⟨(issued_step step bound).2,t,rfl,ty'⟩

open Languages.SystemF.ST ST.Runtime
open Demand (value size size_app)

variable {n m k r : Nat} {D : Scope} {Γ : Env WithST.ops n m} {δ : Fin m → Expr}

def HeapOK (Γ : Env WithST.ops n m) (δ : Fin m → Expr)
    (W : StoreTy WithST.ops n (D.active r k)) (h : Fin k → Expr) :=
  ∀ i, Realizes (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k))
    (h i) (W (i.castAdd D.cells))

def RunBelow (limit : Nat) :=
  ∀ {n m k r} {D : Scope} {Γ : Env WithST.ops n m} {δ : Fin m → Expr}
    {W : StoreTy WithST.ops n (D.active r k)} {h : Fin k → Expr} {e B},
    Locations Γ δ → HeapOK Γ δ W h →
    Realizes (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k)) e
      (st (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) (renameTy (Fin.castAdd (D.regions+1)) B)) →
    size e < limit → ∀ next, Move Γ δ next (Erased.run r ⟨k,h⟩ e) B

private def Advance (limit : Nat) (Γ : Env WithST.ops n m) (t : Tm WithST.ops n m) (A : Ty WithST.ops n) :=
  ∀ δ, Locations Γ δ → size (Untyped.subst δ (erase t)) < limit+1 →
    value (Untyped.subst δ (erase t)) = false → ∀ next, Move Γ δ next (Untyped.subst δ (erase t)) A

/-- §4.4。型抽象・型適用・局所宣言は消去後の大きさを変えないので
型付けの部分導出に帰納する。`run` の本体と関数が要求する引数は真に小さい。 -/
theorem eval_succ {limit} (smaller : EvalBelow limit) (runs : RunBelow limit) :
    EvalBelow (limit+1) := by
  rintro n m Γ δ e A refs ⟨t,u,rfl⟩
  suffices Advance limit Γ t A from this δ refs
  refine IC.Cases.derive (P := fun j => match j with | .has Δ x T => Advance limit Δ x T)
    (IC.Cases.sum ?_ ?_) (annotated_iff.mp u)
  · rintro _ ⟨r,eq⟩ ps ih
    cases r <;> obtain ⟨rfl⟩ := eq <;> intro δ refs small no next
    case varTy i =>
      obtain ⟨_,r,j,a⟩ := refs.atVar i
      change value (δ i) = false at no
      rw [a] at no
      exact Bool.noConfusion (show true = false from no)
    case lamTy => exact Bool.noConfusion (show true = false from no)
    case appTy n m Γ f x A B =>
      rw [erase_app,subst_app] at no small ⊢
      have tx : Realizes Γ δ (Untyped.subst δ (erase x)) A :=
        ⟨x,annotated_iff.mpr (ps (1 : Fin 2)),rfl⟩
      cases v : value (Untyped.subst δ (erase f)) with
      | false =>
        rw [size_app] at small
        obtain ⟨k,y,s,g⟩ := ih (0 : Fin 2) δ refs (by change size (Untyped.subst δ (erase f)) < _; omega) v next
        refine ⟨k,_,?_,Realizes.app g tx⟩
        exact .under (D := WithST.dyn) (i := .eval) (j := .eval)
          (.inl (.embed (i := ()) (j := ()) (.inl (Untyped.subst δ (erase x))))) s
      | true =>
        have tf : Realizes Γ δ (Untyped.subst δ (erase f)) (arr A B) :=
          ⟨f,annotated_iff.mpr (ps (0 : Fin 2)),rfl⟩
        rcases (typed_value refs tf v).apply tx with ⟨yes,_⟩ | ⟨_,step⟩
        · exact Bool.noConfusion (no.symm.trans yes)
        · exact step (fun l h lt => smaller l h (by omega)) next
    case tabsTy n m Γ b C =>
      have ext : Locations (typingParts.weaken Γ) δ := by
        obtain ⟨name,h⟩ := refs
        refine ⟨snoc name next,?_⟩
        intro i
        obtain ⟨j,A,k,eq,v⟩ := h i
        simp only [Parts.weaken,eq,ren_stref]
        exact ⟨j.castSucc,_,k,rfl,by rw [snoc_castSucc]; exact v⟩
      obtain ⟨k,y,s,t,h,eq⟩ := ih (0 : Fin 1) δ ext small no next
      exact ⟨k,y,s,_,annotated_iff.mpr (typingParts.tabsTy (annotated_iff.mp h)),eq⟩
    case tappTy n m Γ e B C =>
      obtain ⟨k,y,s,t⟩ := ih (0 : Fin 1) δ refs small no next
      exact ⟨k,y,s,Realizes.tapp t B⟩
  · rintro _ (⟨n,m,Γ,⟨rfl⟩⟩ | ⟨n,m,Γ,b,⟨rfl⟩⟩ | ⟨n,m,Γ,u⟩) ps ih
    · intro δ _ _ no; exact Bool.noConfusion (show true = false from no)
    · intro δ _ _ no; exact Bool.noConfusion (show true = false from no)
    rcases u with eq | eq | ⟨D,T,(⟨W,x,eq⟩ | ⟨r,k,W,h,x,eq⟩)⟩ | ⟨x,y,B,C,eq⟩
    all_goals obtain ⟨rfl⟩ := eq; intro δ refs small no next
    · exact Bool.noConfusion (show true = false from no)
    · exact Bool.noConfusion (show true = false from no)
    · have eq : Untyped.subst δ (erase (hide D x)) =
          Untyped.subst (resolveEnv δ D) (erase x) := resolveEnv_eq δ D _
      rw [eq] at small no ⊢
      obtain ⟨k,y,s,t⟩ := ih (0 : Fin 1) _ (refs.extend D W) small no next
      exact ⟨k,y,s,Realizes.hide (W := W) t⟩
    · rw [resolve_run] at small ⊢
      refine runs (W := W) refs ?_ ⟨x,annotated_iff.mpr (ps none),(resolveEnv_eq δ _ _).symm⟩
        (Nat.lt_of_succ_lt_succ small) next
      exact fun i => ⟨h i,annotated_iff.mpr (ps (some i)),(resolveEnv_eq δ _ _).symm⟩
    · have ty := annotated_iff.mpr (ps (1 : Fin 2))
      cases v : value (Untyped.subst δ (erase x)) with
      | true => exact Move.of_step (seq_step next δ (Demand.value_final v) ty) (by
          rw [close_seq]; intro p hp; cases hp; exact v)
      | false =>
        rw [close_seq,Demand.size_seq] at small
        rw [close_seq]
        obtain ⟨k,z,s,t,h,rfl⟩ := ih (0 : Fin 2) δ refs (by
          change size (Untyped.subst δ (erase x)) < _; omega) v next
        refine ⟨k,_,?_,_,annotated_iff.mpr (seq_typed (annotated_iff.mp h) (annotated_iff.mp ty)),close_seq δ t y⟩
        exact .under (D := WithST.dyn) (i := .eval) (j := .eval)
          (.inr (.seqFirst (Untyped.subst δ (erase y)))) s

section
variable {p q l : Nat} {Ξ : Env WithST.ops p q} {ε : Fin q → Expr}
  {W : StoreTy WithST.ops n (D.active r k)} {h : Fin k → Expr}

abbrev region (n : Nat) (D : Scope) : Ty WithST.ops (n+(D.regions+1)) :=
  tvar (Fin.natAdd n (0 : Fin (D.regions+1)))

local notation "L" => (D.active r k)
local notation "Δ" => (extendStore Γ L W)
local notation "η" => (resolveEnv δ L)

/-- 位置の消去結果を固定し、型だけを改名する。 -/
def Embeds (Ξ : Env WithST.ops p q) (ε : Fin q → Expr) (Γ : Env WithST.ops n m)
    (δ : Fin m → Expr) (a : Fin p → Fin n) :=
  ∀ i, ∃ j, Γ j = renameTy a (Ξ i) ∧ δ j = ε i

theorem Embeds.keep {a : Fin p → Fin n} (h : Embeds Ξ ε Γ δ a) {e A}
    (t : Realizes Ξ ε e A) : Realizes Γ δ e (renameTy a A) := by
  exact t.rename a (fun i => Classical.choose (h i))
    (fun i => (Classical.choose_spec (h i)).1) (fun i => (Classical.choose_spec (h i)).2)

/-- 実行の一歩で増え得るのは、現領域のセルと終了済み領域の宣言である。
外側の型変数と現領域は固定し、同じヒープを参照する継続の型付けも保つ。 -/
def Grows (Γ : Env WithST.ops n m) (δ : Fin m → Expr) (W : StoreTy WithST.ops n (D.active r k))
    {F : Scope} (U : StoreTy WithST.ops n (F.active r l))
    (a : Fin (n+(D.regions+1)) → Fin (n+(F.regions+1))) :=
  (∀ i, a (Fin.castAdd (D.regions+1) i) = Fin.castAdd (F.regions+1) i) ∧
  renameTy a (region n D) = region n F ∧
  ∀ {e B}, Realizes (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k)) e B →
    Realizes (extendStore Γ (F.active r l) U) (resolveEnv δ (F.active r l)) e (renameTy a B)

theorem Grows.refl (Γ : Env WithST.ops n m) (δ : Fin m → Expr)
    (W : StoreTy WithST.ops n (D.active r k)) : Grows Γ δ W W id :=
  ⟨fun _ => rfl,rfl,fun {_ B} t => by
    erw [show renameTy id B = B from TwoLevel.rename_id _ B]; exact t⟩

theorem Grows.trans {F G : Scope} {j} {U : StoreTy WithST.ops n (F.active r l)}
    {V : StoreTy WithST.ops n (G.active r j)} {a b}
    (u : Grows Γ δ W U a) (v : Grows Γ δ U V b) : Grows Γ δ W V (b ∘ a) := by
  refine ⟨fun i => by rw [Function.comp_apply,u.1,v.1],?_,?_⟩
  · rw [Function.comp_def,← typingParts.rename_rename,u.2.1,v.2.1]
  · intro e B t
    erw [Function.comp_def,← typingParts.rename_rename]
    exact v.2.2 (u.2.2 t)

private def join (D E : Scope) : Scope where
  regions := D.regions + E.regions
  name := Fin.addCases D.name E.name
  cells := D.cells + E.cells
  address := Fin.addCases
    (fun i => ((D.address i).1.castAdd E.regions,(D.address i).2))
    (fun i => (Fin.natAdd D.regions (E.address i).1,(E.address i).2))

/-- `hide E` の宣言を `run` に移す。現領域のセルは常に先頭に置き、
追加する位置の内容型に現れる外側の型変数は `a` で移す。 -/
theorem scope_extend {a} (heap : HeapOK Γ δ W h) (emb : Embeds Ξ ε Δ η a)
    (E : Scope) (V : StoreTy WithST.ops p E) :
    ∃ (F : Scope) (U : StoreTy WithST.ops n (F.active r k))
      (b : Fin (n+(D.regions+1)) → Fin (n+(F.regions+1)))
      (c : Fin (p+E.regions) → Fin (n+(F.regions+1))),
      Grows Γ δ W U b ∧ HeapOK Γ δ U h ∧
      (∀ i, c (Fin.castAdd E.regions i) = b (a i)) ∧
      Embeds (extendStore Ξ E V) (resolveEnv ε E) (extendStore Γ (F.active r k) U)
        (resolveEnv δ (F.active r k)) c := by
  let F := join D E
  let S := F.active r k
  let d : Fin (D.regions+1) → Fin (F.regions+1) :=
    Fin.cases 0 (fun i => (i.castAdd E.regions).succ)
  let b : Fin (n+(D.regions+1)) → Fin (n+(F.regions+1)) :=
    Fin.addCases (Fin.castAdd (F.regions+1)) (Fin.natAdd n ∘ d)
  let c : Fin (p+E.regions) → Fin (n+(F.regions+1)) :=
    Fin.addCases (b ∘ a) (fun i => Fin.natAdd n (Fin.natAdd D.regions i).succ)
  let U : StoreTy WithST.ops n S := Fin.addCases
    (fun i => renameTy b (W (i.castAdd D.cells)))
    (Fin.addCases (fun i => renameTy b (W (Fin.natAdd k i))) (fun i => renameTy c (V i)))
  have outer (i : Fin n) : b (i.castAdd (D.regions+1)) = i.castAdd (F.regions+1) := by
    simp only [b,Fin.addCases_left]
  have active : renameTy b (region n D) = region n F := by
    change tvar (b (Fin.natAdd n (0 : Fin (D.regions+1)))) = _
    simp only [b,d,Fin.addCases_right,Function.comp_apply]; rfl
  have keep : Embeds Δ η (extendStore Γ S U) (resolveEnv δ S) b := by
    intro i
    cases i using Fin.addCases with
    | left i =>
      refine ⟨i.castAdd S.cells,?_,?_⟩
      · simp only [extendStore,Fin.addCases_left]
        erw [typingParts.rename_rename]
        exact congrArg (fun f => renameTy f (Γ i)) (funext outer).symm
      · simp only [resolveEnv,Fin.addCases_left]
    | right i =>
      cases i using Fin.addCases with
      | left i =>
        refine ⟨Fin.natAdd m (i.castAdd F.cells),?_,?_⟩
        · simp only [extendStore,Fin.addCases_right,S,Scope.active,Fin.addCases_left,U]
          erw [ren_stref,active,Fin.addCases_left]
        · simp only [resolveEnv,Fin.addCases_right,S,Scope.active,Fin.addCases_left,Fin.cases_zero]
      | right i =>
        refine ⟨Fin.natAdd m (Fin.natAdd k (i.castAdd E.cells)),?_,?_⟩
        · simp only [extendStore,Fin.addCases_right,S,Scope.active,F,join,Fin.addCases_left,U]
          erw [ren_stref]
          change stref _ _ = stref (tvar (b (Fin.natAdd n (D.address i).1.succ))) _
          simp only [b,d,Fin.addCases_right,Function.comp_apply]; rfl
        · simp only [resolveEnv,Fin.addCases_right,S,Scope.active,F,join,Fin.addCases_left,Fin.cases_succ]
  have prev (i : Fin p) : c (i.castAdd E.regions) = b (a i) := by
    simp only [c,Fin.addCases_left]; rfl
  refine ⟨F,U,b,c,⟨outer,active,fun t => keep.keep t⟩,?_,prev,?_⟩
  · intro i
    have eq : U (i.castAdd F.cells) = renameTy b (W (i.castAdd D.cells)) := by
      unfold U; erw [Fin.addCases_left]; rfl
    rw [eq]; exact keep.keep (heap i)
  · intro i
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨j,t,v⟩ := emb i
      obtain ⟨l,g,u⟩ := keep j
      refine ⟨l,?_,?_⟩
      · erw [g,t,extendStore,Fin.addCases_left,typingParts.rename_rename,typingParts.rename_rename]
        exact congrArg (fun f => renameTy f (Ξ i)) (funext prev).symm
      · simp only [resolveEnv,Fin.addCases_left]; exact u.trans v
    | right i =>
      refine ⟨Fin.natAdd m (Fin.natAdd k (Fin.natAdd D.cells i)),?_,?_⟩
      · simp only [extendStore,Fin.addCases_right,Scope.active,F,join,U]
        erw [ren_stref]
        change stref _ _ = stref (tvar (c (Fin.natAdd p (E.address i).1))) _
        simp only [c,Fin.addCases_right]; rfl
      · simp only [resolveEnv,Fin.addCases_right,Scope.active,F,join,Fin.cases_succ]

theorem HeapOK.annotate (heap : HeapOK Γ δ W h) :
    ∃ g : Fin k → Body WithST.ops n m L,
      (∀ i, Derives WithST.staticRules (.annotated (.has Δ (g i) (W (i.castAdd D.cells))))) ∧
      (fun i => Untyped.subst δ (resolve L (erase (g i)))) = h := by
  obtain ⟨g,ok⟩ := Classical.axiomOfChoice (fun i => heap i)
  exact ⟨g,fun i => (ok i).1,funext fun i => (resolveEnv_eq δ L _).trans (ok i).2⟩

theorem Realizes.pure {x A} (t : Realizes Γ δ x A) (s : Ty WithST.ops n) :
    Realizes Γ δ (Erased.ret x) (st s A) := by
  have g := Realizes.prim Γ δ .pure
  rw [scheme] at g
  have f := (g.specialize s).specialize A
  rw [typingParts.subst_arr,sub_st] at f
  exact f.app t

theorem Realizes.bind {x f s A B} (t : Realizes Γ δ x (st s A))
    (u : Realizes Γ δ f (arr A (st s B))) : Realizes Γ δ (Erased.bindM x f) (st s B) := by
  have g := Realizes.prim Γ δ .bind
  rw [scheme] at g
  have b := ((g.specialize s).specialize A).specialize B
  simp only [typingParts.subst_arr,sub_st] at b
  exact (b.app t).app u

private theorem Realizes.get {x s A} (t : Realizes Γ δ x (stref s A)) :
    Realizes Γ δ (getRef x) (st s A) := by
  refine Realizes.app ⟨_,annotated_iff.mpr (get_typed Γ s A),?_⟩ t
  apply congrArg (Tree.node _); funext j; cases j

private theorem Realizes.set {x y s A} (t : Realizes Γ δ x (stref s A)) (u : Realizes Γ δ y A) :
    Realizes Γ δ (setRef x y) (st s (stref s A)) := by
  refine Realizes.app (Realizes.app ⟨_,annotated_iff.mpr (set_typed Γ s A),?_⟩ t) u
  apply congrArg (Tree.node _); funext j; cases j

/-- `pure` なら元のヒープと返す項、その他のアクションなら一歩後の
ヒープとアクションを型付けする。いずれも局所宣言の追加を許す。 -/
def ExecResult (Γ : Env WithST.ops n m) (δ : Fin m → Expr) (W : StoreTy WithST.ops n (D.active r k))
    (h : Fin k → Expr) (next : Nat) (e : Expr) (A : Ty WithST.ops (n+(D.regions+1))) :=
  ∃ (F : Scope) (l : Nat) (U : StoreTy WithST.ops n (F.active r l)) (g : Fin l → Expr)
    (a : Fin (n+(D.regions+1)) → Fin (n+(F.regions+1))),
    Grows Γ δ W U a ∧ HeapOK Γ δ U g ∧
      ((∃ x, e = Erased.ret x ∧ (⟨k,h⟩ : Heap 0) = ⟨l,g⟩ ∧
        Realizes (extendStore Γ (F.active r l) U) (resolveEnv δ (F.active r l)) x (renameTy a A)) ∨
       ∃ j y, SafeStep (.exec r) (next,⟨k,h⟩,e) (j,⟨l,g⟩,y) ∧
        Realizes (extendStore Γ (F.active r l) U) (resolveEnv δ (F.active r l)) y
          (st (region n F) (renameTy a A)))

local notation "ρ" => (region n D)
variable {next : Nat} {e x y f : Expr} {A B : Ty WithST.ops (n+(D.regions+1))}

theorem ExecResult.step {j} {g : Fin k → Expr} (heap : HeapOK Γ δ W g)
    (s : SafeStep (.exec r) (next,⟨k,h⟩,e) (j,⟨k,g⟩,y))
    (t : Realizes Δ η y (st ρ A)) : ExecResult Γ δ W h next e A := by
  refine ⟨D,k,W,g,id,.refl _ _ _,heap,.inr ⟨j,y,s,?_⟩⟩
  erw [show renameTy id A = A from TwoLevel.rename_id _ A]
  exact t

theorem ExecResult.bind (u : ExecResult Γ δ W h next e A)
    (tf : Realizes Δ η f (arr A (st ρ B))) :
    ExecResult Γ δ W h next (Erased.bindM e f) B := by
  obtain ⟨F,l,U,g,a,grows,heap,z⟩ := u
  have t := grows.2.2 tf
  erw [typingParts.rename_arr,ren_st,grows.2.1] at t
  refine ⟨F,l,U,g,a,grows,heap,.inr ?_⟩
  rcases z with ⟨x,rfl,eq,tx⟩ | ⟨j,y,s,ty⟩
  · rw [eq]
    exact ⟨_,_,.root (.inr (.bindPure next r ⟨l,g⟩ x f)),t.app tx⟩
  · exact ⟨_,_,.under (D := WithST.dyn) (i := .exec r) (j := .exec r)
      (.inr (.underBind r f)) s,ty.bind t⟩

theorem ExecResult.before {F : Scope} {U : StoreTy WithST.ops n (F.active r k)} {a}
    (grows : Grows Γ δ W U a) (u : ExecResult Γ δ U h next e (renameTy a A)) :
    ExecResult Γ δ W h next e A := by
  obtain ⟨G,l,V,g,b,after,heap,z⟩ := u
  refine ⟨G,l,V,g,b ∘ a,grows.trans after,heap,?_⟩
  erw [Function.comp_def,← typingParts.rename_rename]
  exact z

theorem new_result (heap : HeapOK Γ δ W h) (tx : Realizes Δ η x A) :
    ExecResult Γ δ W h next (Erased.newSTRef x) (stref ρ A) := by
  obtain ⟨g,types,rfl⟩ := heap.annotate
  obtain ⟨t,tt,rfl⟩ := tx
  let S := D.active r (k+1)
  let U : StoreTy WithST.ops n S := Fin.addCases
    (snoc (fun j : Fin k => W (j.castAdd D.cells)) A) (fun j => W (Fin.natAdd k j))
  obtain ⟨g',_,step,ps,keep⟩ := newRef_step Γ W next δ A g types t tt
  have growth : Grows Γ δ W U id := by
    refine ⟨fun _ => rfl,rfl,?_⟩
    rintro z B ⟨u,h,rfl⟩
    obtain ⟨v,tv,eq⟩ := keep u B h
    erw [show renameTy id B = B from TwoLevel.rename_id _ B]
    exact ⟨v,tv,(resolveEnv_eq δ S _).symm.trans (eq.trans (resolveEnv_eq δ L _))⟩
  let out := fun u : Body WithST.ops n m S => Untyped.subst δ (resolve S (erase u))
  rw [← resolveEnv_eq]
  have root := Demand.root_of_step step (fun _ eq => nomatch eq)
  refine ⟨D,k+1,U,out ∘ g',id,growth,?_,.inr ⟨_,_,.root root,?_⟩⟩
  · exact fun j => ⟨g' j,ps (some j),(resolveEnv_eq δ S _).symm⟩
  · erw [show renameTy id (stref ρ A) = stref ρ A from TwoLevel.rename_id _ (stref ρ A)]
    exact ⟨_,ps none,(resolveEnv_eq δ S _).symm⟩

private theorem current_cell (refs : Locations Γ δ) (tx : Realizes Δ η x (stref ρ A))
    (v : value x = true) : ∃ i : Fin k, x = loc r i ∧ W (i.castAdd D.cells) = A := by
  obtain ⟨t,ty,rfl⟩ := tx
  obtain ⟨u,j,eq⟩ := canonical_ref (refs.extend L W).atVar v ty
  obtain ⟨rfl,i,rfl,content⟩ := active_location Γ W δ (fun i => (refs.atVar i).1) ty
    ((resolveEnv_eq δ L _).trans eq)
  exact ⟨i,eq,content⟩

theorem exec_get {limit} (ih : EvalBelow limit) (refs : Locations Γ δ) (heap : HeapOK Γ δ W h)
    (tx : Realizes Δ η x (stref ρ A)) (lt : size x < limit) :
    ExecResult Γ δ W h next (getRef x) A := by
  cases v : value x with
  | false =>
    obtain ⟨j,y,s,t⟩ := ih (refs.extend L W) tx lt v next
    exact .step heap (.under (D := WithST.dyn) (i := .eval) (j := .exec r)
      (.inr (.forceGet r ⟨k,h⟩)) s) t.get
  | true =>
    obtain ⟨i,rfl,rfl⟩ := current_cell refs tx v
    refine .step (j := next) heap ?_ ((heap i).pure ρ)
    have s := Dynamics.Tick.root (D := WithST.dyn) (record := access) (a := true) (i := .exec r)
      (.inr (.get next r ⟨k,h⟩ i r))
    have ok : (true && decide (r = r ∧ i.val < k)) = true := by simp [i.isLt]
    change WithST.dyn.Tick access _ _ true _ (true && decide (r = r ∧ i.val < k)) at s
    rw [ok] at s; exact s

theorem exec_set {limit} (ih : EvalBelow limit) (refs : Locations Γ δ) (heap : HeapOK Γ δ W h)
    (tx : Realizes Δ η x (stref ρ A)) (ty : Realizes Δ η y A) (lt : size x < limit) :
    ExecResult Γ δ W h next (setRef x y) (stref ρ A) := by
  cases v : value x with
  | false =>
    obtain ⟨j,z,s,t⟩ := ih (refs.extend L W) tx lt v next
    exact .step heap (.under (D := WithST.dyn) (i := .eval) (j := .exec r)
      (.inr (.forceSet r ⟨k,h⟩ y)) s) (t.set ty)
  | true =>
    obtain ⟨i,rfl,rfl⟩ := current_cell refs tx v
    have newHeap : HeapOK Γ δ W (fun j => if j = i then y else h j) := by
      intro j
      dsimp only
      split
      · subst j; exact ty
      · exact heap j
    refine .step (j := next) newHeap ?_ (tx.pure ρ)
    have s := Dynamics.Tick.root (D := WithST.dyn) (record := access) (a := true) (i := .exec r)
      (.inr (.set next r ⟨k,h⟩ i r y))
    have ok : (true && decide (r = r ∧ i.val < k)) = true := by simp [i.isLt]
    change WithST.dyn.Tick access _ _ true _ (true && decide (r = r ∧ i.val < k)) at s
    rw [ok] at s; exact s

def ExecBelow (limit : Nat) :=
  ∀ {n m k r} {D : Scope} {Γ : Env WithST.ops n m} {δ : Fin m → Expr}
    {W : StoreTy WithST.ops n (D.active r k)} {h : Fin k → Expr} {e A},
    Locations Γ δ → HeapOK Γ δ W h →
    Realizes (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k)) e (st (region n D) A) →
    size e < limit → ∀ next, ExecResult Γ δ W h next e A

/-- `hide` の内側では状態型の添字が変わる。外側の実行中の領域への
改名を追跡し、各操作の型引数に同じ改名を施す。 -/
private theorem exec_value {limit} (ev : EvalBelow (limit+1)) (ex : ExecBelow limit)
    (refs : Locations Γ δ) {s T} (v : View Ξ ε e (st s T)) (lt : size e < limit+1) :
    ∀ {D : Scope} {W : StoreTy WithST.ops n (D.active r k)}
      (a : Fin p → Fin (n+(D.regions+1))), HeapOK Γ δ W h →
      Embeds Ξ ε (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k)) a →
      renameTy a s = region n D → ExecResult Γ δ W h next e (renameTy a T) := by
  generalize eq : st s T = C at v
  induction v <;> try cases eq
  case hidden E V _ ih =>
    intro D W a heap emb reg
    obtain ⟨F,U,b,c,grows,heap',prev,emb'⟩ := scope_extend heap emb E V
    have same (B : Ty WithST.ops _) :
        renameTy c (renameTy (Fin.castAdd E.regions) B) = renameTy b (renameTy a B) := by
      erw [typingParts.rename_rename,typingParts.rename_rename]
      exact congrArg (fun f => renameTy f B) (funext prev)
    apply ExecResult.before grows
    rw [← same]
    exact ih lt (ren_st _ _ _).symm c heap' emb' (by erw [same,reg,grows.2.1])
  all_goals
    have args := eq_of_heq (Tree.node.inj eq).2
    cases congrFun args true; cases congrFun args false
    intro D W a heap emb reg
  case pure t =>
    refine ⟨D,k,W,h,id,.refl _ _ _,heap,.inl ⟨_,rfl,rfl,?_⟩⟩
    have u := emb.keep t
    exact (Grows.refl Γ δ W).2.2 u
  case bind t u =>
    have tx := emb.keep t
    have tf := emb.keep u
    erw [ren_st,reg] at tx
    erw [typingParts.rename_arr,ren_st,reg] at tf
    simp only [Erased.bindM,size_app] at lt
    exact (ex refs heap tx (by omega) next).bind tf
  case new t =>
    erw [ren_stref,reg]
    exact new_result heap (emb.keep t)
  case get t =>
    have tx := emb.keep t
    erw [ren_stref,reg] at tx
    exact exec_get ev refs heap tx (by rw [getRef,size_app] at lt; omega)
  case set t u =>
    have tx := emb.keep t
    erw [ren_stref,reg] at tx ⊢
    exact exec_set ev refs heap tx (emb.keep u) (by simp only [setRef,size_app] at lt; omega)

theorem exec_succ {limit} (ev : EvalBelow (limit+1)) (ex : ExecBelow limit) :
    ExecBelow (limit+1) := by
  intro n m k r D Γ δ W h e A refs heap t lt next
  cases v : value e with
  | false =>
    obtain ⟨j,y,s,u⟩ := ev (refs.extend _ W) t lt v next
    exact .step heap (.under (D := WithST.dyn) (i := .eval) (j := .exec r)
      (.inr (.ordinary r ⟨k,h⟩)) s) u
  | true =>
    have view := typed_value (refs.extend _ W) t v
    have u := exec_value (h := h) (next := next) ev ex refs view lt id heap
      (fun i => ⟨i,(TwoLevel.rename_id _ _).symm,rfl⟩) rfl
    erw [show renameTy id A = A from TwoLevel.rename_id _ A] at u
    exact u

theorem ExecResult.run {T : Ty WithST.ops n}
    (u : ExecResult Γ δ W h next e (renameTy (Fin.castAdd (D.regions+1)) T)) :
    Move Γ δ next (Erased.run r ⟨k,h⟩ e) T := by
  obtain ⟨F,l,U,g,a,grows,heap,z⟩ := u
  have outer : renameTy a (renameTy (Fin.castAdd (D.regions+1)) T) =
      renameTy (Fin.castAdd (F.regions+1)) T := by
    rw [typingParts.rename_rename,funext grows.1]
  erw [outer] at z
  rcases z with ⟨x,rfl,_,tx⟩ | ⟨j,y,s,t,ty,eq⟩
  · exact ⟨_,_,.root (.inr (.exit next r ⟨k,h⟩ x)),Realizes.hide (W := U) tx⟩
  · obtain ⟨b,tb,rfl⟩ := heap.annotate
    rw [← resolveEnv_eq] at eq
    subst y
    obtain ⟨_,ok⟩ := run_step Γ U j δ b T t s.step (by
      intro i; change Option (Fin l) at i
      cases i with
      | none => exact ty
      | some i => exact tb i)
    exact ⟨_,_,.under (D := WithST.dyn) (i := .exec r) (j := .eval) (.inr (.underRun r)) s,
      _,ok,resolve_run δ b t⟩

end

/-- §4.4 の判断の順序を帰納段の中で表す。同じ大きさでは必ず通常評価を
先に示す。ヒープに格納した項の大きさには制約を置かない。 -/
theorem simultaneous (limit : Nat) : EvalBelow limit ∧ ExecBelow limit := by
  induction limit with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ lt; exact False.elim (Nat.not_lt_zero _ lt)
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ limit ih =>
    have ev : EvalBelow (limit+1) :=
      eval_succ ih.1 (fun refs heap t lt next => (ih.2 refs heap t lt next).run)
    exact ⟨ev,exec_succ ev ih.2⟩

theorem exec_next {W : StoreTy WithST.ops n (D.active r k)} {h : Fin k → Expr} {e A}
    (refs : Locations Γ δ) (heap : HeapOK Γ δ W h)
    (t : Realizes (extendStore Γ (D.active r k) W) (resolveEnv δ (D.active r k)) e (st (region n D) A))
    (next : Nat) : ExecResult Γ δ W h next e A :=
  (simultaneous (size e+1)).2 refs heap t (Nat.lt_succ_self _) next

theorem eval_next (next : Nat) {t : Closed WithST.ops} {A}
    (ht : Derives WithST.staticRules (.annotated (.has Fin.elim0 t A))) :
    WithST.dyn.Final .eval (next,erase t) ∨
      ∃ j u, SafeStep .eval (next,erase t) (j,erase u) ∧
        Derives WithST.staticRules (.annotated (.has Fin.elim0 u A)) := by
  cases v : value (erase t) with
  | true => exact .inl (Demand.value_final v)
  | false =>
    have id (x : Expr) : Untyped.subst Untyped.var x = x :=
      TwoLevel.subst_id (Untyped.ops ⊕ₛ target) x
    have u : Realizes Fin.elim0 Untyped.var (erase t) A := ⟨t,ht,id _⟩
    obtain ⟨j,_,s,y,ty,rfl⟩ := (simultaneous (size (erase t)+1)).1
      ⟨Fin.elim0,fun i => Fin.elim0 i⟩ u (Nat.lt_succ_self _) v next
    rw [id] at s
    exact .inr ⟨j,y,s,ty⟩

/-- 定理1。公開項を含む開始判断の任意の型付き構成からの有限実行。 -/
theorem soundness : ETS.Soundness WithST := by
  apply soundness_iff.mpr
  intro next e A t _
  rcases eval_next next t with v | ⟨j,y,s,u⟩
  · exact .inl v
  · exact .inr ⟨j,y,s.step,u⟩

theorem progress : ETS.Progress WithST :=
  ((ETS.soundness_iff WithST .start).mp soundness).1

theorem erasureSafety : ErasureSafety := erasureSafety_of_soundness soundness

/-- 観測付きの一歩は、型付けから構成した一歩と根の観測まで一致する。 -/
theorem isolation {z z' : State} {A b} (ok : OK WithST .eval z A)
    (s : WithST.dyn.Tick access .eval z true z' b) : b = true := by
  obtain ⟨n,e⟩ := z
  obtain ⟨_,t,rfl,ty⟩ := eval_ok.mp ok
  rcases eval_next n ty with v | ⟨_,_,step,_⟩
  · exact False.elim (Demand.halt_of_ready (i := .eval) (x := (n,erase t))
      (Demand.final_value v) ⟨z',s.step⟩)
  · exact (Demand.tick_unique s step).2

/-- §4.4。閉じた公開項から到達した任意の構成について、型付きの証人と
進行性を得る。任意の文脈の根で行う次の読書きも現領域の範囲内に限る。 -/
theorem typeSafety {e A} (t : Typed e A) {z : State}
    (steps : WithST.dyn.Steps .eval (0,compile e) z) :
    OK WithST .eval z A ∧ WithST.dyn.CanProgress .eval z ∧
      ∀ z' b, WithST.dyn.Tick access .eval z true z' b → b = true := by
  obtain ⟨ok,prog⟩ := eval_soundness_iff.mp soundness _ _ _ (compile_ok t) steps
  exact ⟨ok,prog,fun _ _ s => isolation ok s⟩

/-- 定理1の隔離。任意の評価文脈の穴で起きる読出し・書込みの位置は、
その穴のヒープに属する。根規則が検査しない領域番号の一致も従う。 -/
theorem access_isolated {e A} (t : Typed e A) {next s i : Nat} {H : Heap 0} {x : Expr}
    (E : Ctx WithST.dyn.Frame (.exec r) .eval)
    (steps : WithST.dyn.Steps .eval (0,compile e)
      (plug (C := WithST.dyn.Config) (Frame := WithST.dyn.Frame) WithST.dyn.fill E (next,H,x)))
    {y} (root : WithST.dyn.root (.exec r) (next,H,x) y)
    (op : x = getRef (loc s i) ∨ ∃ z, x = setRef (loc s i) z) :
    s = r ∧ i < H.1 := by
  have h := (typeSafety t steps).2.2 _ _ (Dynamics.Tick.context E root)
  rcases op with rfl | ⟨z,rfl⟩ <;>
    change (true && decide (s = r ∧ i < H.1)) = true at h <;> simpa using h

/-- `eqSTRef` の引数がともに位置に到達すると、両者の領域番号は一致する。 -/
theorem comparison_isolated {z : State} {A next r i t j}
    (E : Ctx WithST.dyn.Frame .eval .eval)
    (ok : OK WithST .eval z A)
    (steps : WithST.dyn.Steps .eval z
      (plug (C := WithST.dyn.Config) (Frame := WithST.dyn.Frame) WithST.dyn.fill E
        (next,Erased.eqSTRef (loc r i) (loc t j)))) : r = t := by
  have h := (eval_soundness_iff.mp soundness _ _ _ ok steps).1
  have s := isolation h (.context E (.inr (.compare next r i t j)))
  change (true && (r == t)) = true at s
  simpa using s

section
local notation "ι" => Signature.extendRight Runtime.ops
local notation "∅Γ" => (Fin.elim0 : Env WithST.ops 0 0)
local notation "∅δ" => (Untyped.var : Fin 0 → Expr)

private def resultTy (D : Scope) (B : Ty WithST.source 1) : Ty WithST.ops (0+(D.regions+1)) :=
  renameTy (fun _ => Fin.natAdd 0 (0 : Fin (D.regions+1))) (ι B)

private theorem resolved {D : Scope} (t : Body WithST.ops 0 0 D) :
    Untyped.subst (resolveEnv ∅δ D) (erase t) = resolve D (erase t) :=
  (resolveEnv_eq ∅δ D _).symm.trans (TwoLevel.subst_id (Untyped.ops ⊕ₛ target) (resolve D (erase t)))

/-- `.exec r` の結果型は状態変数一つの下で固定される。ストアの内容型だけは
実行中に追加された局所宣言を参照してよい。 -/
theorem exec_ok {next : Nat} {H : Heap 0} {e : Expr} {B : Ty WithST.source 1} :
    OK WithST (.exec r) (next,H,e) B ↔
      issued next (Erased.run r H e) ∧
      ∃ (D : Scope) (W : StoreTy WithST.ops 0 (D.active r H.1)),
        HeapOK ∅Γ ∅δ W H.2 ∧ Realizes (extendStore ∅Γ (D.active r H.1) W)
          (resolveEnv ∅δ (D.active r H.1)) e (st (region 0 D) (resultTy D B)) := by
  change Derives WithST.staticRules (.execution next (Erased.run r H e) (ι B)) ↔ _
  constructor
  · intro t
    cases t with
    | apply s ps =>
      rcases s with (s | s) | (⟨_,_,eq⟩ | ⟨_,_,eq⟩ | ⟨_,_,_,_,⟨eq⟩⟩ | ⟨j,u,k,D,W,h,x,T,ok,⟨eq⟩⟩)
      · cases s
      · cases s
      all_goals try cases eq
      obtain ⟨rfl,he,rfl⟩ := Erased.Judgment.execution.inj eq
      change Erased.run u ⟨k,fun i => resolve (D.active u k) (erase (h i))⟩
        (resolve (D.active u k) (erase x)) = Erased.run r H e at he
      obtain ⟨rfl,hg,hx⟩ := Demand.Form.run.inj (congrArg Demand.form he)
      change (⟨k,fun i => resolve (D.active u k) (erase (h i))⟩ : Heap 0) = H at hg
      change resolve (D.active u k) (erase x) = e at hx
      subst H e
      exact ⟨ok.down,D,W,fun i => ⟨h i,ps (some i),resolved _⟩,x,ps none,resolved _⟩
  · obtain ⟨k,g⟩ := H
    dsimp only
    rintro ⟨ok,D,W,heap,x,t,rfl⟩
    obtain ⟨h,ht,rfl⟩ := heap.annotate
    have id (x : Expr) : Untyped.subst ∅δ x = x := TwoLevel.subst_id (Untyped.ops ⊕ₛ target) x
    simp only [id,resolved] at ok ⊢
    refine .apply (.inr (.inr (.inr (.inr ⟨next,r,k,D,W,h,x,ι B,⟨ok⟩,⟨rfl⟩⟩)))) ?_
    intro i; change Option (Fin k) at i
    cases i with
    | none => exact t
    | some i => exact ht i

private theorem exec_safe {z : Config (.exec r)} {B} (ok : OK WithST (.exec r) z B) :
    Demand.ready (.exec r) z = true ∧ WithST.dyn.Final (.exec r) z ∨
    ∃ z', SafeStep (.exec r) z z' ∧ OK WithST (.exec r) z' B := by
  obtain ⟨next,⟨k,h⟩,e⟩ := z
  obtain ⟨bound,D,W,heap,t⟩ := exec_ok.mp ok
  obtain ⟨F,l,U,g,a,grows,heap',z⟩ :=
    exec_next ⟨Fin.elim0,fun i => Fin.elim0 i⟩ heap t next
  rcases z with ⟨x,rfl,_⟩ | ⟨j,y,s,ty⟩
  · exact .inl ⟨rfl,.apply (.inr (.inr ⟨x,rfl⟩)) (fun i => nomatch i)⟩
  · have same : a (Fin.natAdd 0 (0 : Fin (D.regions+1))) = Fin.natAdd 0 (0 : Fin (F.regions+1)) := by
      have eq := grows.2.1
      change tvar (E := WithST.ops) (a (Fin.natAdd 0 (0 : Fin (D.regions+1)))) = _ at eq
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Tree.node.inj eq).1)).2
    have res : renameTy a (resultTy D B) = resultTy F B := by
      unfold resultTy; erw [typingParts.rename_rename,same]
    erw [res] at ty
    exact .inr ⟨_,s,exec_ok.mpr ⟨(issued_step s.step bound).2,F,U,heap',ty⟩⟩

theorem exec_soundness (r : Nat) : SoundnessAt WithST (.exec r) := by
  apply (ETS.soundness_iff WithST (.exec r)).mpr
  constructor
  · intro z B t
    rcases exec_safe t with ⟨_,v⟩ | ⟨z',s,_⟩
    · exact .inl v
    · exact .inr ⟨_,s.step⟩
  · intro z z' B t s
    rcases exec_safe t with ⟨no,_⟩ | ⟨y,step,ty⟩
    · exact False.elim (Demand.halt_of_ready no ⟨z',s⟩)
    · exact step_unique step.step s ▸ ty

theorem exec_isolation {z z' : Config (.exec r)} {B b} (ok : OK WithST (.exec r) z B)
    (s : WithST.dyn.Tick access (.exec r) z true z' b) : b = true := by
  rcases exec_safe ok with ⟨no,_⟩ | ⟨_,step,_⟩
  · exact False.elim (Demand.halt_of_ready no ⟨z',s.step⟩)
  · exact (Demand.tick_unique s step).2

theorem soundnessAt (i : WithST.dyn.Mode) : SoundnessAt WithST i := by
  change Mode at i
  cases i with
  | start => exact soundness
  | eval => exact eval_soundness_iff.mp soundness
  | exec r => exact exec_soundness r

theorem preservation : ETS.Preservation WithST :=
  fun i => ((ETS.soundness_iff WithST i).mp (soundnessAt i)).2

end

theorem finite_isolation {e A} (t : Typed e A) {z b l}
    (steps : WithST.dyn.Segment access .eval l (0,compile e) true z b) : b = true := by
  suffices ∀ {x : State}, WithST.dyn.Segment access .eval l x true z b →
      OK WithST .eval x A → b = true from this steps (compile_ok t)
  clear steps
  induction l with
  | zero => exact fun s _ => s.zero.2.symm
  | succ l ih =>
    intro x s ok
    obtain ⟨y,c,step,rest⟩ := s.uncons
    obtain rfl := isolation ok step
    exact ih rest (preservation .eval x y A ok step.step)

end Languages.SystemF.WithST
