import Languages.SystemFC.LocalState.Safety
import Languages.SystemFC.LocalState.Observation.Public

/-! Public syntax for Theorem 2. The context's sole free variable may occur any number of times,
even under binders. Substitute in public syntax before observation and apply the static
substitution lemma to the injected image. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind
local notation "inj" => Signature.extendRight Runtime.ops
variable {g : WithPrelude source} {A : Ty source 0} {x y : Closed} {n m : Nat}

def reserved (n : Nat) : World ops := List.replicate n (.retired Fin.elim0 0 [])

private theorem reservedScope (n : Nat) : Scoped g (reserved n) .empty := by
  refine scoped_iff.mpr ⟨?_,(fun _ _ _ h => by cases h),?_⟩
  · intro r
    have free : unused (Env.empty (E := ops)) r := by intro _ _ h; cases h
    rw [reserved,List.getElem?_replicate]
    split <;> simp [free]
  · intro k ks d xs mem
    cases (List.mem_replicate.mp mem).2
    exact ⟨(fun i => nomatch i),fun _ h => by cases h⟩

theorem reservedOK (n : Nat) (h : Holds g (.has .empty (inj x) (inj A))) :
    OK (WithST g) (WithST g).start (reserved n,inj x) (inj A) :=
  ok_iff.mpr ⟨.focus (plainPublic x) (reservedScope n),h⟩

theorem typed_iff : Typed g x A ↔ Holds g (.has .empty (inj x) (inj A)) :=
  ⟨fun h => (ok_iff.mp h).2,reservedOK 0⟩

def Observes (g : WithPrelude source) (A : Ty source 0) (C : Context) : Prop :=
  Holds g (.has (.tm .empty (inj A)) (inj C) unitTy)

private theorem scopeInj {s} {γ δ : V.Scope s} (a : (SystemFC.ops ⊕ₛ source).Term s γ) (p : γ = δ) :
    inj (inScope a p) = inScope (inj a) p := by cases p; rfl
private theorem constantInj (h : TyConst source) : inj (constant (n := n) h) = constant (inj h) := by
  apply congrArg (Tree.node _); funext i; cases i; exact scopeInj ..
private theorem unitInj : inj (dataTy (E := source) unitName) = dataTy unitName :=
  congrArg (Tree.node _) (funext fun i => nomatch i)

theorem plugTyped {C} (c : Observes g A C) (t : Typed g x A) : Typed g (plug C x) unitTy := by
  apply typed_iff.mpr
  rw [plug,Erased.extend_closed_subst]
  rw [unitTy,constantInj,unitInj,← Base.substId (constant (E := ops) (n := 0) (dataTy unitName))]
  have empty : (Fin.elim0 : Fin 0 → Ty ops 0) = tvar := funext fun i => nomatch i
  rw [empty]
  refine termSubst c (plainPublic (w := []) (d := 0) C) Base.validEmpty
    (fun {_ _ _} h => by cases h) (fun i => nomatch i) (fun i => nomatch i) ?_
    (fun _ => plainPublic x)
  intro i
  cases i using Fin.lastCases with
  | cast i => nomatch i
  | last => simp only [Env.terms,snoc_last,Base.substId]; exact typed_iff.mp t

namespace Public

private theorem appInj (a b : Tm source n 0 m) : inj (app a b) = app (inj a) (inj b) := by
  apply congrArg (Tree.node _); funext i; cases i <;> exact scopeInj ..
private theorem tappInj (a : Tm source n 0 m) (B) : inj (tapp a B) = tapp (inj a) (inj B) := by
  apply congrArg (Tree.node _); funext i; cases i <;> exact scopeInj ..
private theorem tabsInj (k) (a : Tm source (n+1) 0 m) : inj (tabs k a) = tabs k (inj a) := by
  apply congrArg (Tree.node _); funext i; cases i; exact scopeInj ..
private theorem lamInj (B) (a : Tm source n 0 (m+1)) : inj (lam B a) = lam (inj B) (inj a) := by
  apply congrArg (Tree.node _); funext i; cases i <;> exact scopeInj ..
private theorem opInj (p) : inj (ST.op (E := source) (n := n) (u := 0) (m := m) p) = ST.op p :=
  congrArg (Tree.node _) (funext fun i => nomatch i)
private theorem tyappInj (a b : Ty source n) : inj (tyapp a b) = tyapp (inj a) (inj b) := by
  apply congrArg (Tree.node _); funext i; cases i <;> exact scopeInj ..
private theorem refInj : inj (refHead (E := source)) = refHead :=
  congrArg (Tree.node _) (funext fun i => nomatch i)

private theorem weakenHas {Γ : Env ops 1 0 m} (ok : Holds g (.valid Γ)) (t : Typed g x A) :
    Holds g (.has Γ (inj (weaken x)) (renameTy Fin.elim0 (inj A))) := by
  rw [weaken,Erased.extend_closed_subst,Base.renameAsSubst]
  rw [show (Fin.elim0 : Fin 0 → Ty ops 1) = fun i => tvar (Fin.elim0 i) from funext fun i => nomatch i]
  exact termSubst (typed_iff.mp t) (plainPublic (w := []) (d := 0) x) ok
    (fun {_ _ _} h => by cases h) (fun i => nomatch i) (fun i => nomatch i)
    (fun i => nomatch i) (fun i => nomatch i)

private theorem runHasType {T : Ty ops 0} {e : Tm ops 1 0 0}
    (a : Holds g (.kind .empty T star))
    (t : Holds g (.has (.ty .empty star) e (st (tvar 0) (renameTy Fin.elim0 T)))) :
    Holds g (.has .empty (runST T (tabs star e)) T) := by
  have f := primHas (validOfKind a) .runST
  rw [scheme] at f
  have h := instHas f a
  instantiateOp h
  rw [show (Fin.elim0 : Fin 0 → Fin 1) = Fin.castSucc from funext fun i => nomatch i] at t
  exact Base.appHas h (Base.tabsHas t)

variable (wf : PreservationReq g)
include wf

theorem pureTyped (t : Typed g x A) : Typed g (runPure A x) A := by
  apply typed_iff.mpr
  simp only [runPure,ST.runST,ret,op2,appInj,tappInj,tabsInj,opInj,Erased.extend_renameTy,
    tvar,Signature.extendRight_var]
  have ok := Base.validTy (validOfHas (typed_iff.mp t)) star
  have v := weakenHas ok t
  exact runHasType (termRegular wf (typed_iff.mp t))
    (retHas (Base.kindVar ok 0) (termRegular wf v) v)

theorem writeReadTyped (u : Typed g x A) (v : Typed g y A) : Typed g (runWriteRead A x y) A := by
  apply typed_iff.mpr
  simp only [runWriteRead,ST.runST,bindM,newSTRef,writeSTRef,readSTRef,op2,appInj,tappInj,
    tabsInj,lamInj,opInj,Erased.extend_renameTy,tvar,var,Signature.extendRight_var,
    stref,bin,unitTy,tyappInj,constantInj,refInj,unitInj]
  have ok := Base.validTy (validOfHas (typed_iff.mp u)) star
  have t := weakenHas ok u
  have k : Holds g (.kind (.ty .empty star) (tvar 0) star) := Base.kindVar ok 0
  have a := termRegular wf t
  have ref := kindRef k a
  have one := Base.validTm ref
  have unit := kindUnit one
  have two := Base.validTm unit
  have s := kindUnder k ref
  have b := kindUnder a ref
  refine runHasType (termRegular wf (typed_iff.mp u))
    (bindHas k ref a (newHas k a t) (lamHas (bindHas s unit b
      (writeHas s b ?_ (weakenHas one v)) (lamHas (readHas (kindUnder s unit) (kindUnder b unit) ?_)))))
  · exact Base.varHas one 0
  · exact Base.varHas two 0

end Public
end Languages.SystemFC.WithST
