import Languages.SystemF.API.Fix
import Languages.SystemF.API.ST.Store

/-! Moggi & Sabry (2001), §6.1. Erase type abstractions, type applications and lambda type
annotations. Retain region IDs and addresses to compare reference identity. -/
namespace Languages.SystemF
open ETS ETS.Binding

abbrev WithST.source := Fix.ops ⊕ₛ ST.ops
abbrev WithST.ops := WithST.source ⊕ₛ ST.Runtime.ops
instance : Signature.Path Fix.ops WithST.source := .left .here
instance : Signature.Path ST.ops WithST.source := .right .here
instance : Signature.Path Fix.ops WithST.ops := .left (.left .here)
instance : Signature.Path ST.ops WithST.ops := .left (.right .here)
instance : Signature.Path ST.Runtime.ops WithST.ops := .right .here

namespace ST.Erased

inductive Op : TwoLevel.Cat → Type where
  | prim (p : Prim) : Op .tm
  | getST : Op .tm
  | setST : Op .tm
  | loc (r i : Nat) : Op .tm
  | run (r k : Nat) : Op .tm
  | seq : Op .tm

def ops : Syntax where
  Op := Op
  children := fun {_} a => match a with
    | .seq => ⟨Bool, fun _ => .term (fun _ => 0) 0⟩
    | .prim _ | .getST | .setST | .loc .. => ⟨Empty, Empty.elim⟩
    | .run _ k => ⟨Option (Fin k), fun _ => .term (fun _ => 0) 0⟩

abbrev target := Fix.ops ⊕ₛ ops
instance : Signature.Path Fix.ops target := .left .here
private abbrev path : Signature.Path ops (Untyped.ops ⊕ₛ target) := .right (.right .here)
abbrev Term := Untyped.Term target
abbrev Heap (m : Nat) := Σ k, Fin k → Term m
variable {m : Nat}

def op (p : Prim) : Term m := path.node (.prim p) ⟪⟫
def getST : Term m := path.node .getST ⟪⟫
def setST : Term m := path.node .setST ⟪⟫
def loc (r i : Nat) : Term m := path.node (.loc r i) ⟪⟫
def run (r : Nat) (h : Heap m) (e : Term m) : Term m :=
  path.node (.run r h.1) fun | none => e | some i => h.2 i
def seq (x y : Term m) : Term m := path.node .seq ⟪x,y⟫

def resolve (D : Runtime.Scope) (e : Term (m+D.cells)) : Term m :=
  Untyped.subst (Fin.addCases Untyped.var fun i =>
    let (r,j) := D.address i
    loc (D.name r) j) e

private def Target : Sigma (TwoLevel.scopes Unit).Scope → Type
  | ⟨.ty,_⟩ => Unit
  | ⟨.tm,γ⟩ => Term γ.2

private def project : ∀ {i}, Tree (SystemF.ops ⊕ₛ WithST.ops).container i → Target i
  | ⟨.ty,_⟩, _ => ()
  | ⟨.tm,_⟩, .node (.inl i) _ => Untyped.var i
  | ⟨.tm,_⟩, .node (.inr (.inl .lam)) c => Untyped.lam (project (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => Untyped.app (project (c true)) (project (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl .tabs)) c =>
    let body := project (c ())
    body
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) c => project (c true)
  | ⟨.tm,_⟩, .node (.inr (.inr (.inl (.inl .fix)))) _ => Fix.erased
  | ⟨.tm,_⟩, .node (.inr (.inr (.inl (.inr (.op p))))) _ => op p
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .getST))) _ => getST
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .setST))) _ => setST
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run r k D)))) c =>
    let L := D.active r k
    run r ⟨k,fun i => resolve L (project (c (some i)))⟩ (resolve L (project (c none)))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.hide D)))) c => resolve D (project (c ()))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) c =>
    seq (project (c true)) (project (c false))
termination_by structural _ t => t

def erase (t : Tm WithST.ops n m) : Term m := project t

private abbrev syntaxST := SystemF.ops ⊕ₛ WithST.ops
private abbrev syntaxU := Untyped.ops ⊕ₛ target

private theorem rename_resolve {q} (D : Runtime.Scope) (g : Fin m → Fin q) (x : Term (m+D.cells)) :
    Untyped.rename g (resolve D x) = resolve D (Untyped.rename
      (Fin.addCases (motive := fun _ => Fin (q+D.cells)) (fun i => (g i).castAdd D.cells) (Fin.natAdd q)) x) := by
  unfold resolve
  rw [Untyped.subst_rename]
  refine (TwoLevel.rename_subst syntaxU (s := .tm) (γ := (fun _ => 0,m+D.cells))
    (δ := (fun _ => 0,m)) (θ := (fun _ => 0,q))
    (TwoLevel.tvar _,Fin.addCases Untyped.var (fun j => loc (D.name (D.address j).1) (D.address j).2))
    ((fun _ => id),g) x).trans ?_
  apply congrArg (fun σ => Untyped.subst (m := m+D.cells) (k := q) σ x)
  funext i
  cases i using Fin.addCases <;>
    simp only [Function.comp_apply,Fin.addCases_left,Fin.addCases_right]
  · rfl
  · apply congrArg (Tree.node _); funext j; cases j

private def Reindexed : ∀ {i}, Tree syntaxST.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => ∀ {v : TwoLevel.Counts Unit} {q} (f : Ren u v) (g : Fin m → Fin q),
      project (TwoLevel.rename syntaxST (s := .tm) (γ := (u,m)) (δ := (v,q)) (f,g) t) =
        Untyped.rename g (project t : Term m)

private theorem project_rename {i} (t : Tree syntaxST.container i) : Reindexed t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    unfold Reindexed
    intro v q f g
    rcases a with a | a
    · rfl
    change project (TwoLevel.rename syntaxST _ (syntaxST.node a c)) = _
    unfold TwoLevel.rename
    erw [Signature.Action.run_node]
    rcases a with a | ((a | a) | a) <;> cases a
    all_goals simp only [Signature.node,project]
    case tabs =>
      have eq : (TwoLevel.ren syntaxST).lift (γ := (u,m)) (δ := (v,q))
          (.term (fun _ => 1) 0) (f,g) = (liftRen f (fun _ => 1),g) :=
        Prod.ext rfl (TwoLevel.addCases_zero g (Fin.natAdd q))
      erw [eq]
      exact ih () _ g
    case tapp =>
      erw [TwoLevel.lift_ren_term_zero]
      exact ih true f g
    case hide D =>
      erw [rename_resolve]
      congr 1
      exact ih () (liftRen f (fun _ => D.regions)) _
    all_goals
      unfold Untyped.rename TwoLevel.rename
      erw [Signature.Action.run_node]
      apply congrArg (Tree.node _)
      funext j
      cases j
    case lam.unit =>
      have eq : (TwoLevel.ren syntaxU).lift (γ := (fun _ => 0,m)) (δ := (fun _ => 0,q))
          (.term (fun _ => 0) 1) ((fun _ => id),g) =
            ((fun _ => id),Fin.addCases (motive := fun _ => Fin (q+1))
              (fun i => (g i).castSucc) (Fin.natAdd q)) :=
        Prod.ext (TwoLevel.lift_zero (fun _ => id)) rfl
      erw [eq]
      exact ih false (liftRen f (fun _ => 0)) _
    case run.none r k D =>
      erw [TwoLevel.lift_ren_term_zero]
      refine Eq.trans ?_ (rename_resolve (D.active r k) g (project (c none))).symm
      apply congrArg (resolve (m := q) (D.active r k))
      exact ih none (liftRen f (fun _ => (D.active r k).regions)) _
    case run.some r k D j =>
      erw [TwoLevel.lift_ren_term_zero]
      refine Eq.trans ?_ (rename_resolve (D.active r k) g (project (c (some j)))).symm
      apply congrArg (resolve (m := q) (D.active r k))
      exact ih (some j) (liftRen f (fun _ => (D.active r k).regions)) _
    all_goals
      erw [TwoLevel.lift_ren_term_zero,TwoLevel.lift_ren_term_zero]
      first | exact ih true f g | exact ih false f g

/-- §4.2. Only term variable renaming survives erasure. Addresses of bound locations stay fixed. -/
theorem erase_rename {p q} (f : Fin n → Fin p) (g : Fin m → Fin q) (e : Tm WithST.ops n m) :
    erase (rename f g e) = Untyped.rename g (erase e) :=
  project_rename e (v := fun _ => p) (fun _ => f) g

theorem liftTypes {u v : TwoLevel.Counts Unit} {m : Nat}
    (σ : TwoLevel.Images syntaxST u v) (k : TwoLevel.Counts Unit) (l : Nat) :
    (TwoLevel.sub syntaxST).lift (γ := (u,m)) (δ := (v,m)) (.term k l)
      (σ,TwoLevel.var syntaxST) = (TwoLevel.up syntaxST k σ,TwoLevel.var syntaxST) := by
  apply Prod.ext
  · rfl
  · funext i
    cases i using Fin.addCases <;>
      simp only [TwoLevel.scopes,TwoLevel.sub,Fin.addCases_left,Fin.addCases_right,
        TwoLevel.rename_var]

private theorem subst_resolve {q} (D : Runtime.Scope) (s : Fin m → Term q) (x : Term (m+D.cells)) :
    Untyped.subst s (resolve D x) = resolve D (Untyped.subst (Untyped.liftSub D.cells s) x) := by
  unfold resolve
  rw [Untyped.subst_subst,Untyped.subst_subst]
  apply congrArg (fun σ => Untyped.subst σ x)
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [Function.comp_apply,Untyped.liftSub,Fin.addCases_left,Untyped.subst_rename]
    refine (TwoLevel.subst_id syntaxU (s j)).symm.trans ?_
    apply congrArg (fun σ : Fin q → Term q => Untyped.subst σ (s j))
    funext a; simp only [Function.comp_apply,Fin.addCases_left]; rfl
  | right j =>
    simp only [Function.comp_apply,Untyped.liftSub,Fin.addCases_right]
    change Untyped.subst s (loc _ _) =
      Fin.addCases (motive := fun _ => Term q) Untyped.var
        (fun a => loc (D.name (D.address a).1) (D.address a).2) (Fin.natAdd q j)
    rw [Fin.addCases_right]
    apply congrArg (Tree.node _); funext a; cases a

private def Preserved : ∀ {i}, Tree syntaxST.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => ∀ {v q} (σ : TwoLevel.Images syntaxST u v)
      (s : Fin m → TwoLevel.Tm syntaxST v q),
      project (TwoLevel.subst syntaxST (s := .tm) (γ := (u,m)) (δ := (v,q)) (σ,s) t) =
        Untyped.subst (fun j => project (s j)) (project t : Term m)

/-- Type binders disappear. Extend the substitution by the number of term binders, including local
store locations. -/
private theorem project_lift {u v q} (σ : TwoLevel.Images syntaxST u v)
    (s : Fin m → TwoLevel.Tm syntaxST v q) (k : TwoLevel.Counts Unit) (l : Nat)
    {x : TwoLevel.Tm syntaxST (extend u k) (m+l)} (ih : Preserved x) :
    project (TwoLevel.subst syntaxST (s := .tm) (γ := (extend u k,m+l)) (δ := (extend v k,q+l))
      ((TwoLevel.sub syntaxST).lift (γ := (u,m)) (δ := (v,q)) (.term k l) (σ,s)) x) =
    Untyped.subst (Untyped.liftSub l (fun j => project (s j))) (project x) := by
  refine (ih (TwoLevel.up syntaxST k σ) (q := q+l) (Fin.addCases
    (fun i => TwoLevel.rename syntaxST (s := .tm) (γ := (v,q)) (δ := (extend v k,q+l))
      ((fun w => Fin.castAdd (k w)),Fin.castAdd l) (s i))
    (fun j => TwoLevel.var syntaxST (Fin.natAdd q j)))).trans ?_
  apply congrArg (fun τ => Untyped.subst τ (project x))
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [Untyped.liftSub,Fin.addCases_left]
    exact project_rename (s j) (v := extend v k) (fun w => Fin.castAdd (k w)) (Fin.castAdd l)
  | right j => simp only [Untyped.liftSub,Fin.addCases_right]; rfl

private theorem project_subst {i} (t : Tree syntaxST.container i) : Preserved t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    unfold Preserved
    intro v q σ s
    rcases a with a | a
    · rfl
    change project (TwoLevel.subst syntaxST _ (syntaxST.node a c)) = _
    unfold TwoLevel.subst
    erw [Signature.Action.run_node]
    rcases a with a | ((a | a) | a) <;> cases a
    all_goals simp only [Signature.node,project]
    case lam =>
      erw [Untyped.subst_lam]
      congr 1
      exact project_lift σ s (fun _ => 0) 1 (ih false)
    case tabs =>
      have eq := project_lift σ s (fun _ => 1) 0 (ih ())
      erw [Untyped.liftSub_zero] at eq
      exact eq
    case tapp =>
      erw [TwoLevel.lift_term_zero]
      exact ih true σ s
    case hide D =>
      erw [subst_resolve]
      congr 1
      exact project_lift σ s (fun _ => D.regions) D.cells (ih ())
    all_goals
      unfold Untyped.subst TwoLevel.subst
      erw [Signature.Action.run_node]
      apply congrArg (Tree.node _)
      funext j
      cases j
    case run.none r k D =>
      erw [TwoLevel.lift_term_zero]
      let L := D.active r k
      refine Eq.trans ?_ (subst_resolve L (fun j => project (s j)) (project (c none))).symm
      exact congrArg (resolve (m := q) L) (project_lift σ s (fun _ => L.regions) L.cells (ih none))
    case run.some r k D j =>
      erw [TwoLevel.lift_term_zero]
      let L := D.active r k
      refine Eq.trans ?_ (subst_resolve L (fun a => project (s a)) (project (c (some j)))).symm
      exact congrArg (resolve (m := q) L) (project_lift σ s (fun _ => L.regions) L.cells (ih (some j)))
    all_goals
      erw [TwoLevel.lift_term_zero,TwoLevel.lift_term_zero]
      first | exact ih true σ s | exact ih false σ s

/-- Erasing simultaneous substitution from §4.2 leaves only substitution of erased terms. -/
theorem erase_subst {p q} (σ : Fin n → Ty WithST.ops p) (s : Fin m → Tm WithST.ops p q)
    (e : Tm WithST.ops n m) :
    erase (subst σ s e) = Untyped.subst (erase ∘ s) (erase e) :=
  project_subst e (v := fun _ => p) (fun _ => σ) s

/-- Type substitution leaves the erased term unchanged even when the result contains free type
variables. -/
theorem erase_subst_types {p} (σ : Fin n → Ty WithST.ops p) (e : Tm WithST.ops n m) :
    erase (subst σ var e) = erase e :=
  (erase_subst σ var e).trans (TwoLevel.subst_id syntaxU (erase e))

def compile (t : Tm WithST.source n m) : Term m :=
  erase (Signature.extendRight ST.Runtime.ops t)

/-- Prevent reuse of region IDs, including in lambda bodies and nested stores. -/
def issued (next : Nat) : ∀ {i}, Tree (Untyped.ops ⊕ₛ target).container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,_⟩, .node a c =>
    (match a with
      | .inr (.inr (.inr (.loc r _))) | .inr (.inr (.inr (.run r _))) => r < next
      | _ => True) ∧ ∀ j, issued next (c j)
termination_by structural _ t => t

namespace issued
variable {n k : Nat}

theorem app {f x : Term m} :
    issued n (Untyped.app f x) ↔ issued n f ∧ issued n x :=
  ⟨fun h => ⟨h.2 true,h.2 false⟩,fun h => ⟨trivial,fun | true => h.1 | false => h.2⟩⟩

theorem lam {b : Term (m+1)} : issued n (Untyped.lam b) ↔ issued n b :=
  ⟨fun h => h.2 (),fun h => ⟨trivial,fun _ => h⟩⟩

theorem run {r} {h : Heap m} {e : Term m} :
    issued n (Erased.run r h e) ↔ r < n ∧ (∀ j, issued n (h.2 j)) ∧ issued n e :=
  ⟨fun t => ⟨t.1,fun j => t.2 (some j),t.2 none⟩,
   fun t => ⟨t.1,fun | some j => t.2.1 j | none => t.2.2⟩⟩

theorem seq {x y : Term m} : issued n (Erased.seq x y) ↔ issued n x ∧ issued n y :=
  ⟨fun h => ⟨h.2 true,h.2 false⟩,fun h => ⟨trivial,fun | true => h.1 | false => h.2⟩⟩

theorem loc {r i} : issued n (Erased.loc (m := m) r i) ↔ r < n :=
  ⟨fun h => h.1,fun h => ⟨h,fun j => nomatch j⟩⟩

theorem op {p} : issued n (Erased.op (m := m) p) := ⟨trivial,fun j => nomatch j⟩

theorem mono {i} {t : Tree syntaxU.container i} (h : issued n t) (le : n ≤ k) : issued k t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    refine ⟨?_,fun j => ih j (h.2 j)⟩
    rcases a with a | a | a | a <;> try trivial
    cases a <;> first | trivial | exact Nat.lt_of_lt_of_le h.1 le

private def Renamed (n : Nat) : ∀ {i}, Tree syntaxU.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,γ⟩, t => ∀ {δ} (r : TwoLevel.Ren (V := Unit) .tm γ δ), issued n t →
      issued n (TwoLevel.rename syntaxU (s := .tm) (γ := γ) (δ := δ) r t)

private theorem renamed {i} (t : Tree syntaxU.container i) : Renamed n t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    intro δ r h
    rcases a with a | a
    · exact ⟨trivial,fun j => nomatch j⟩
    change issued n (TwoLevel.rename syntaxU r (syntaxU.node a c))
    unfold TwoLevel.rename
    erw [Signature.Action.run_node]
    rcases a with a | a | a <;> cases a
    all_goals
      refine ⟨h.1,fun j => ?_⟩
      first | exact ih j _ (h.2 j) | cases j

private def Substituted (n : Nat) : ∀ {i}, Tree syntaxU.container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(u,m)⟩, t => ∀ {v q} (σ : TwoLevel.Images syntaxU u v)
      (s : Fin m → TwoLevel.Tm syntaxU v q), (∀ j, issued n (s j)) → issued n t →
      issued n (TwoLevel.subst syntaxU (s := .tm) (γ := (u,m)) (δ := (v,q)) (σ,s) t)

private theorem substituted {i} (t : Tree syntaxU.container i) : Substituted n t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    intro v q σ s ok h
    rcases a with a | a
    · exact ok a
    change issued n (TwoLevel.subst syntaxU _ (syntaxU.node a c))
    unfold TwoLevel.subst
    erw [Signature.Action.run_node]
    rcases a with a | a | a <;> cases a
    all_goals
      refine ⟨h.1,fun j => ?_⟩
      first | refine ih j _ _ ?_ (h.2 j) | cases j
    all_goals
      intro b
      cases b using Fin.addCases with
      | left i =>
        simp only [Fin.addCases_left]
        exact renamed (s i) _ (ok i)
      | right i =>
        simp only [Fin.addCases_right]
        exact ⟨trivial,fun j => nomatch j⟩

/-- Preserve an upper bound on region IDs in the body and argument of a β-redex under
substitution. -/
theorem subst {s : Fin m → Term k} {t : Term m}
    (h : issued n t) (ok : ∀ j, issued n (s j)) : issued n (Untyped.subst s t) :=
  substituted t (TwoLevel.tvar _) s ok h

private def Public : ∀ {i}, Tree (SystemF.ops ⊕ₛ WithST.source).container i → Prop
  | ⟨.ty,_⟩, _ => True
  | ⟨.tm,(_,m)⟩, t => issued 0 (project (Signature.extendRight Runtime.ops t) : Term m)

private theorem public_tree {i} (t : Tree (SystemF.ops ⊕ₛ WithST.source).container i) :
    Public t := by
  induction t with
  | @node i a c ih =>
    obtain ⟨s,γ⟩ := i
    cases s
    · trivial
    obtain ⟨u,m⟩ := γ
    rcases a with a | a | a | a
    · exact ⟨trivial,fun j => nomatch j⟩
    · cases a with
      | lam => exact lam.mpr (ih false)
      | app => exact app.mpr ⟨ih true,ih false⟩
      | tabs => exact ih ()
      | tapp => exact ih true
    · cases a; exact ⟨trivial,fun j => nomatch j⟩
    · cases a; exact op

theorem compile (e : Tm WithST.source n m) : issued 0 (Erased.compile e) := public_tree e

end issued
end ST.Erased
end Languages.SystemF
