import Languages.SystemFC.LocalState.Regions.Path
import Languages.SystemFC.LocalState.Typing.Consistency

/-! Region isolation in Theorem 1. Determine region and address as soon as location matching
completes, without a root reduction derivation. Both comparison operands may be retired. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Role

variable {g : WithPrelude source} {n m u r i j : Nat} {Γ : Env ops n u m}
  {s A B C : Ty ops n} {x y e : Tm ops n u m} {ρ τ : Region} {w : World ops}
  {h : Heap ops n u m}

private theorem matched (ty : Holds g (.has Γ x (stref s A)))
    (a : Matches (loc ρ i B) x) :
    Holds g (.has Γ (loc ρ i B) (stref (region ρ) B)) ∧
      (region ρ = s ∨ ∃ γ, Holds g (.coEq Γ γ N (region ρ) s)) := by
  cases a with
  | bare =>
    obtain ⟨_,rfl,rfl⟩ := Base.binInj (locInv ty).1
    exact ⟨ty,.inl rfl⟩
  | cast γ =>
    obtain ⟨_,a,co⟩ := Base.castInv ty
    cases (locInv a).1
    let rs : Fin 2 → Role := Fin.cases N (fun _ => R)
    have decl : rolesAt (globals g) refHead rs := ⟨_,[],rfl⟩
    exact ⟨a,.inr ⟨_,Base.coNth (xs := Fin.cases (region ρ) (fun _ : Fin 1 => B))
      (ys := Fin.cases s (fun _ : Fin 1 => A)) decl
      ⟨(by intro cs eq; cases eq),(by intro k eq; cases eq)⟩ co 0⟩⟩

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

private theorem nominal {Γ : Env ops n 0 m}
    (a : region ρ = s ∨ ∃ γ, Holds g (.coEq Γ γ N (region ρ) s)) :
    TypeJoin (globals g) (region ρ) N s := by
  rcases a with rfl | ⟨_,co⟩
  · exact ⟨_,.inl rfl,.inl rfl⟩
  · exact joinOfCoEq wf good co

theorem live_address {Γ : Env ops n 0 m} {h : Heap ops n 0 m} {x : Tm ops n 0 m}
    (heap : HeapTyped g Γ r h)
    (ty : Holds g (.has (extendStore Γ r h.2.1) x (stref s A)))
    (same : TypeJoin (globals g) s N (region (.live r))) (a : Matches (loc ρ i B) x) :
    ρ = .live r ∧ ∃ lt : i < h.1, B = h.2.1 ⟨i,lt⟩ := by
  obtain ⟨p,q⟩ := matched ty a
  have eq := nominalRegions good (TypeJoin.trans (ready wf) good (nominal wf good q) same)
  obtain ⟨_,_,k,mem,rfl,rfl⟩ := (locInv p).2.2 r eq
  have unique := storeUnique heap.2.1 mem (List.mem_cons_self (a := storeSig r h.1 h.2.1))
  cases unique
  exact ⟨eq,k.isLt,rfl⟩

theorem access_before_step {T}
    (E : Ctx (Frames g) (exec n u m Γ r) (.inl .top))
    (ok : OK (WithST g) (WithST g).start (enclose E (w,h,e)) T)
    (op : Access x e) (a : Matches (loc ρ i B) x) :
    ρ = .live r ∧ ∃ lt : i < h.1, B = h.2.1 ⟨i,lt⟩ := by
  obtain ⟨rfl,rfl,heap,_,_,_,ty,q⟩ := typed_context E (w,h,e) ok
  cases op with
  | read =>
    obtain ⟨rfl,p⟩ := getInv ty
    exact live_address wf good heap p (joinOfCoEq wf good (stateEq q)) a
  | write =>
    obtain ⟨rfl,p,_⟩ := setInv ty
    exact live_address wf good heap p (joinOfCoEq wf good (stateEq q)) a

def SameStore (Γ : Env ops n u m) (w : World ops) (i j : Nat) (B C : Ty ops n) : Region → Prop
  | .live r => ∃ l, ∃ ts : Fin l → Ty ops n, storeSig r l ts ∈ Γ.localDecls ∧
      ∃ (p : i < l) (q : j < l), B = ts ⟨i,p⟩ ∧ C = ts ⟨j,q⟩
  | .retired r => (∃ d, World.lookup w d r i = some B) ∧ (∃ d, World.lookup w d r j = some C)

theorem comparison_isolated {T}
    (E : Ctx (Frames g) (eval n u m Γ) (.inl .top))
    (ok : OK (WithST g) (WithST g).start (enclose E (w,eqSTRef s A x y)) T)
    (a : Matches (loc ρ i B) x) (b : Matches (loc τ j C) y) :
    ρ = τ ∧ SameStore Γ w i j B C ρ ∧ (decide (ρ = τ ∧ i = j) = true ↔ i = j) := by
  obtain ⟨rfl,rfl,_,ty⟩ := typed_context E (w,eqSTRef s A x y) ok
  obtain ⟨_,tx,ty⟩ := compareInv ty
  obtain ⟨px,qx⟩ := matched tx a
  obtain ⟨py,qy⟩ := matched ty b
  have eq := nominalRegions good
    (TypeJoin.trans (ready wf) good (nominal wf good qx) (nominal wf good qy).symm)
  subst τ
  refine ⟨rfl,?_,by simp⟩
  cases ρ with
  | live r =>
    obtain ⟨l,ts,k,mk,rfl,rfl⟩ := (locInv px).2.2 r rfl
    obtain ⟨_,_,v,mv,rfl,rfl⟩ := (locInv py).2.2 r rfl
    cases storeUnique (validOfHas tx) mk mv
    exact ⟨l,ts,mk,k.isLt,v.isLt,rfl,rfl⟩
  | retired r =>
    have p := present_context E (w,eqSTRef s A x y) (present_stack (ok_iff.mp ok).1).1
    obtain ⟨u,v⟩ := present_compare (x := x) (y := y) (s := s) (A := A) p
    exact ⟨(present_match a u).2 r rfl,(present_match b v).2 r rfl⟩

end Languages.SystemFC.WithST
