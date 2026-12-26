import Languages.SystemFC.LocalState.Regions.Focus
import Languages.SystemFC.LocalState.Typing.Primitives
import Languages.SystemFC.LocalState.Typing.Formation

/-! Path lemma for Theorem 1. During `exec` the type T inside a cast need not be syntactically ST.
Compose representational equalities along the path to an action in the current region. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open Base (coRefl coSub coTrans)

variable {g : WithPrelude source} {n u m r : Nat} {Γ : Env ops n u m}
  {s t A B : Ty ops n} {γ : Co ops n u} {h : Heap ops n u m}

def AtExec (g : WithPrelude source) (Γ : Env ops n u m) (r : Nat) (z : State ops n u m) : Prop :=
  HeapTyped g Γ r z.1 ∧ ∃ T B q, Holds g (.has (extendStore Γ r z.1.2.1) z.2 T) ∧
    Holds g (.coEq (extendStore Γ r z.1.2.1) q R T (st (region (.live r)) B))

def AtFocus (g : WithPrelude source) : ∀ i, ST.Config ops i → Prop
  | .inl .top, x => ∃ A, Holds g (.has .empty x A)
  | .inl (.eval _ u m Γ), x | .inl (.val _ u m Γ), x =>
    u = 0 ∧ m = 0 ∧ ∃ A, Holds g (.has Γ x A)
  | .inr (.exec _ u m Γ r), z => u = 0 ∧ m = 0 ∧ AtExec g Γ r z

variable {i j : ST.Mode ops}

theorem typed_frame (f : Frames g i j) {x : ST.Config ops i}
    (a : AtFocus g j (act g f x)) : AtFocus g i x := by
  rcases f with ⟨f|e⟩ | f | e
  · cases f
    case observe => exact ⟨rfl,rfl,a⟩
    all_goals
      obtain ⟨hu,hm,T,t⟩ := a
      refine ⟨hu,hm,?_⟩
    case sTAbsCong => exact ⟨_,(Base.tabsInv t).choose_spec.2⟩
    case sAppCong => exact ⟨_,(Base.appInv t).choose_spec.1⟩
    case sTAppCong =>
      obtain ⟨_,_,_,h,_⟩ := Base.tappInv t
      exact ⟨_,h⟩
    case sCAppCong =>
      obtain ⟨_,_,_,_,h,_⟩ := Base.cappInv t
      exact ⟨_,h⟩
    case sCastCong => exact ⟨_,(Base.castInv t).choose_spec.1⟩
    case sCaseCong =>
      obtain ⟨_,_,_,_,_,_,_,h,_⟩ := Base.casesInv t
      exact ⟨_,h⟩
  · cases e
  · cases f
    all_goals
      obtain ⟨hu,hm,p⟩ := a
      refine ⟨hu,hm,?_⟩
    case underRun =>
      obtain ⟨T,t⟩ := p
      obtain ⟨c,k⟩ := runInv t
      obtain ⟨heap,action⟩ := execInv c
      have ok := heap.2.1
      exact ⟨heap,_,T,_,action,coSub (coRefl (kindST (storeKind ok) (kindInStore ok k)))⟩
    case ordinary =>
      obtain ⟨_,_,_,_,t,_⟩ := p
      exact ⟨_,t⟩
    case underCast =>
      obtain ⟨heap,_,B,_,t,q⟩ := p
      obtain ⟨_,a,c⟩ := Base.castInv t
      exact ⟨heap,_,B,_,a,coTrans c q⟩
    case underBind =>
      obtain ⟨heap,_,_,_,t,q⟩ := p
      obtain ⟨rfl,a,_,s,k,_⟩ := bindInv t
      exact ⟨heap,_,_,_,a,stateCong (j := stHead) rfl s (storeKind heap.2.1) k (stateEq q)⟩
    case forceGet =>
      obtain ⟨_,_,_,_,t,_⟩ := p
      exact ⟨_,(getInv t).2⟩
    case forceSet =>
      obtain ⟨_,_,_,_,t,_⟩ := p
      exact ⟨_,(setInv t).2.1⟩
    case matchRead => exact ⟨_,(readInv p.choose_spec).2⟩
    case matchWrite => exact ⟨_,(writeInv p.choose_spec).2.1⟩
    case eqLeft => exact ⟨_,(compareInv p.choose_spec).2.1⟩
    case eqRight => exact ⟨_,(compareInv p.choose_spec).2.2⟩
    case seqFirst => exact (seqInv p.choose_spec).1
  · cases e

theorem typed_context (E : Ctx (Frames g) i (.inl .top)) (x : World ops × ST.Config ops i)
    {A} (ok : OK (WithST g) (WithST g).start (enclose E x) A) : AtFocus g i x.2 := by
  have ty : AtFocus g (.inl .top) (enclose E x).2 := ⟨A,(ok_iff.mp ok).2⟩
  clear ok
  generalize (.inl .top : ST.Mode ops) = j at E ty
  induction E with
  | hole => exact ty
  | wrap f _ ih => exact ih (typed_frame f ty)

end Languages.SystemFC.WithST
