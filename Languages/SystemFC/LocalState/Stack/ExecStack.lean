import Languages.SystemFC.LocalState.Stack.MatchStack
import Languages.SystemFC.LocalState.Regions.Focus

/-! Correspondence between `exec` paths and ordinary evaluation paths. The heap is suspended where
ordinary evaluation takes over. Casts and `bind` in execution frames share the inner heap. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (unScope)
variable {g : WithPrelude source} {n r : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {x y : Tm ops n 0 0} {s A B : Ty ops n} {q : Co ops n 0} {h : Heap ops n 0 0}

def Waiting (w : World ops) (r : Nat) (h : Heap ops n 0 0) : Prop :=
  w[r]? = some .live ∧ ∀ i, plain w n (h.2.1 i) ∧ plain w n (h.2.2 i)

theorem toOrdinary (wait : Waiting w r h) (a : EvalStack g w (extendStore Γ r h.2.1) x) :
    ExecStack g w Γ r (h,x) := by
  refine Stack.wrap (plugFrame := act g) (.inr (.inl (.ordinary _ _ _ r Γ h))) ?_ a
  exact fun _ p => ⟨wait.1,wait.2,p⟩

theorem plainGet : plain w n (getST s A x) ↔ plain w n s ∧ plain w n A ∧ plain w n x := by
  constructor
  · intro p
    exact ⟨plain_scope.mp (p (.inl true)),plain_scope.mp (p (.inl false)),
      plain_scope.mp (p (.inr ()))⟩
  · rintro ⟨u,v,t⟩ ((_ | _)|⟨⟩)
    · exact plain_scope.mpr v
    · exact plain_scope.mpr u
    · exact plain_scope.mpr t

theorem plainSet : plain w n (setST s A x y) ↔
    plain w n s ∧ plain w n A ∧ plain w n x ∧ plain w n y := by
  constructor
  · intro p
    exact ⟨plain_scope.mp (p (.inl true)),plain_scope.mp (p (.inl false)),
      plain_scope.mp (p (.inr true)),plain_scope.mp (p (.inr false))⟩
  · rintro ⟨u,v,t,p⟩ ((_ | _)|(_|_))
    · exact plain_scope.mpr v
    · exact plain_scope.mpr u
    · exact plain_scope.mpr p
    · exact plain_scope.mpr t

inductive ExecView (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0)
    (r : Nat) (h : Heap ops n 0 0) : Tm ops n 0 0 → Prop where
  | ordinary {x : Tm ops n 0 0} : Waiting w r h → EvalStack g w (extendStore Γ r h.2.1) x → ExecView g w Γ r h x
  | cast {x : Tm ops n 0 0} {q : Co ops n 0} : ExecStack g w Γ r (h,x) → plain w n q → ExecView g w Γ r h (castTm x q)
  | bind {x y : Tm ops n 0 0} {s A B : Ty ops n} : ExecStack g w Γ r (h,x) →
      plain w n (tapp (op2 (u := 0) (m := 0) .bind s A) B) → plain w n y →
      ExecView g w Γ r h (bindM s A B x y)
  | get {x : Tm ops n 0 0} {s A : Ty ops n} : Waiting w r h → EvalStack g w (extendStore Γ r h.2.1) x →
      plain w n s → plain w n A → ExecView g w Γ r h (getST s A x)
  | set {x y : Tm ops n 0 0} {s A : Ty ops n} : Waiting w r h → EvalStack g w (extendStore Γ r h.2.1) x →
      plain w n s → plain w n A → plain w n y → ExecView g w Γ r h (setST s A x y)

theorem execView {z : State ops n 0 0} (a : ExecStack g w Γ r z) : ExecView g w Γ r z.1 z.2 := by
  cases a with
  | focus p v => exact .ordinary ⟨p.1,p.2.1⟩ (.focus p.2.2 v)
  | wrap f ok t =>
    obtain ⟨u,h⟩ := (present_stack t).2
    have b := ok u h
    rcases f with ⟨f⟩|f|e
    · cases f
    · cases f
      case ordinary => exact .ordinary ⟨b.1,b.2.1⟩ t
      case underCast => exact .cast t (plainCast.mp b.2.2).2
      case underBind =>
        obtain ⟨k,y⟩ := plainApp.mp b.2.2
        exact .bind t (plainApp.mp k).1 y
      case forceGet =>
        obtain ⟨s,a,_⟩ := plainGet.mp b.2.2
        exact .get ⟨b.1,b.2.1⟩ t s a
      case forceSet =>
        obtain ⟨s,a,_,y⟩ := plainSet.mp b.2.2
        exact .set ⟨b.1,b.2.1⟩ t s a y
    · cases e

theorem execCast (a : ExecStack g w Γ r (h,castTm x q)) :
    ExecStack g w Γ r (h,x) ∧ plain w n q := by
  have v : ExecView g w Γ r h (castTm x q) := execView a
  generalize eq : castTm x q = t at v
  cases v <;> try cases eq
  case ordinary wait b =>
    obtain ⟨c,p⟩ := evalCast b
    exact ⟨toOrdinary wait c,p⟩
  case cast b p =>
    have cs := eq_of_heq (Tree.node.inj eq).2
    cases unScope (congrFun cs true)
    cases unScope (congrFun cs false)
    exact ⟨b,p⟩

theorem execBind (a : ExecStack g w Γ r (h,bindM s A B x y)) :
    ExecStack g w Γ r (h,x) ∧ plain w n (tapp (op2 (u := 0) (m := 0) .bind s A) B) ∧
      plain w n y := by
  have v : ExecView g w Γ r h (bindM s A B x y) := execView a
  generalize eq : bindM s A B x y = t at v
  cases v <;> try cases eq
  case ordinary wait b =>
    obtain ⟨u,p⟩ := evalBind b
    obtain ⟨k,v⟩ := plainApp.mp p
    obtain ⟨m,d⟩ := plainApp.mp k
    exact ⟨.focus ⟨wait.1,wait.2,d⟩ u,m,v⟩
  case bind b p t =>
    obtain ⟨e,rfl⟩ := appParts eq
    obtain ⟨opEq,rfl⟩ := appParts e
    exact ⟨b,opEq.symm ▸ p,t⟩

theorem execGet (a : ExecStack g w Γ r (h,getST s A x)) :
    Waiting w r h ∧ EvalStack g w (extendStore Γ r h.2.1) x ∧ plain w n s ∧ plain w n A := by
  have v : ExecView g w Γ r h (getST s A x) := execView a
  generalize eq : getST s A x = t at v
  cases v <;> try cases eq
  case ordinary wait b =>
    obtain ⟨u,p⟩ := evalGet b
    obtain ⟨m,d,z⟩ := plainGet.mp p
    exact ⟨wait,.focus z u,m,d⟩
  case get wait b p q =>
    have cs := eq_of_heq (Tree.node.inj eq).2
    cases unScope (congrFun cs (.inl true))
    cases unScope (congrFun cs (.inl false))
    cases unScope (congrFun cs (.inr ()))
    exact ⟨wait,b,p,q⟩

theorem execSet (a : ExecStack g w Γ r (h,setST s A x y)) :
    Waiting w r h ∧ EvalStack g w (extendStore Γ r h.2.1) x ∧
      plain w n s ∧ plain w n A ∧ plain w n y := by
  have v : ExecView g w Γ r h (setST s A x y) := execView a
  generalize eq : setST s A x y = t at v
  cases v <;> try cases eq
  case ordinary wait b =>
    obtain ⟨u,p⟩ := evalSet b
    obtain ⟨m,d,z,y⟩ := plainSet.mp p
    exact ⟨wait,.focus z u,m,d,y⟩
  case set wait b p q u =>
    have cs := eq_of_heq (Tree.node.inj eq).2
    cases unScope (congrFun cs (.inl true))
    cases unScope (congrFun cs (.inl false))
    cases unScope (congrFun cs (.inr true))
    cases unScope (congrFun cs (.inr false))
    exact ⟨wait,b,p,q,u⟩

theorem execPartial (no : p ≠ Prim.readSTRef)
    (a : ExecStack g w Γ r (h,app (op2 p s A) x)) :
    Scoped g w (extendStore Γ r h.2.1) ∧ Waiting w r h ∧ plain w n (app (op2 p s A) x) := by
  have v : ExecView g w Γ r h (app (op2 p s A) x) := execView a
  generalize eq : app (op2 p s A) x = t at v
  cases v <;> try cases eq
  case ordinary wait b =>
    obtain ⟨u,p⟩ := evalPartial no b
    exact ⟨u,wait,p⟩
  case bind => cases (appParts eq).1

end Languages.SystemFC.WithST
