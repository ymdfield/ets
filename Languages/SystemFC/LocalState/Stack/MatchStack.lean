import Languages.SystemFC.LocalState.Stack.EvalStack

/-! Reference matching paths. Even a derivation following ordinary function application yields a
stack with the reference argument as its hole. Moving to the right comparison operand requires
a match on the left. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {x y f : Tm ops n 0 0} {s A B : Ty ops n} {p : Prim}

def primHead : ∀ {i}, Tree (S).container i → Option Prim
  | ⟨.tm,_⟩,.node (.inr (.inl .app)) cs
  | ⟨.tm,_⟩,.node (.inr (.inl .tapp)) cs
  | ⟨.tm,_⟩,.node (.inr (.inl .capp)) cs => primHead (cs true)
  | ⟨.tm,_⟩,.node (.inr (.inr (.inl (.op p)))) _ => some p
  | _,_ => none
termination_by structural _ t => t

private theorem headScope {γ δ : V.Scope .tm} (t : (S).Term .tm γ) (h : γ = δ) :
    primHead (inScope t h) = primHead t := by cases h; rfl

theorem headApp (f x : Tm ops n 0 0) : primHead (app f x) = primHead f := headScope ..
theorem headTapp (f : Tm ops n 0 0) (A) : primHead (tapp f A) = primHead f := headScope ..
theorem headCapp (f : Tm ops n 0 0) (q) : primHead (capp f q) = primHead f := headScope ..
theorem headOp (p) (s A : Ty ops n) : primHead (op2 (u := 0) (m := 0) p s A) = some p := by
  rw [op2,headTapp,headTapp]; rfl

theorem ordinaryApp (h : EvalStack g w Γ (app f x)) (no : primHead f ≠ some .readSTRef)
    (nw : primHead f ≠ some .writeSTRef) (ne : primHead f ≠ some .eqSTRef) :
    EvalStack g w Γ f ∧ plain w n x := by
  rcases evalApp h with a | ⟨_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩
  · exact a
  · exact False.elim (no (headOp ..))
  · exact False.elim (nw ((headApp ..).trans (headOp ..)))
  all_goals exact False.elim (ne ((headApp ..).trans (headOp ..)))

theorem evalMatch {t i} (m : Matches (loc t i A) x) (h : EvalStack g w Γ x) :
    Scoped g w Γ ∧ plain w n x := by
  cases m with
  | bare => exact evalLoc h
  | cast =>
    obtain ⟨a,b⟩ := evalCast h
    obtain ⟨u,v⟩ := evalLoc a
    exact ⟨u,plainCast.mpr ⟨v,b⟩⟩

theorem evalOp2 (h : EvalStack g w Γ (op2 p s A)) :
    Scoped g w Γ ∧ plain w n (op2 (u := 0) (m := 0) p s A) := by
  obtain ⟨t,b⟩ := evalTapp h
  obtain ⟨u,c⟩ := evalTapp t
  exact ⟨evalOp u,plainTapp.mpr ⟨plainTapp.mpr ⟨(fun i => nomatch i),c⟩,b⟩⟩

theorem evalPartial (no : p ≠ .readSTRef) (h : EvalStack g w Γ (app (op2 p s A) x)) :
    Scoped g w Γ ∧ plain w n (app (op2 p s A) x) := by
  rcases evalApp h with ⟨a,b⟩ | ⟨_,_,e,_⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩
  · obtain ⟨u,v⟩ := evalOp2 a
    exact ⟨u,plainApp.mpr ⟨v,b⟩⟩
  · have eq := congrArg primHead e
    rw [headOp,headOp] at eq
    exact False.elim (no (Option.some.inj eq))
  all_goals cases e

theorem evalRead (h : EvalStack g w Γ (readSTRef s A x)) :
    plain w n (op2 (u := 0) (m := 0) .readSTRef s A) ∧ EvalStack g w Γ x := by
  rcases evalApp h with ⟨a,b⟩ | ⟨_,_,_,q,t⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩
  · obtain ⟨u,v⟩ := evalOp2 a
    exact ⟨v,.focus b u⟩
  · exact ⟨q,t⟩
  all_goals cases e

theorem appParts {x y z t : Tm ops n 0 0} (h : app x y = app z t) : x = z ∧ y = t := by
  have cs := eq_of_heq (Tree.node.inj h).2
  exact ⟨Base.unScope (congrFun cs true),Base.unScope (congrFun cs false)⟩

theorem evalWrite (h : EvalStack g w Γ (writeSTRef s A x y)) :
    plain w n (op2 (u := 0) (m := 0) .writeSTRef s A) ∧ EvalStack g w Γ x ∧ plain w n y := by
  rcases evalApp h with ⟨a,b⟩ | ⟨_,_,e,_⟩ | ⟨_,_,_,e,q,t,b⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩
  · obtain ⟨u,v⟩ := evalPartial (by intro e; cases e) a
    obtain ⟨l,r⟩ := plainApp.mp v
    exact ⟨l,.focus r u,b⟩
  · cases e
  · obtain ⟨eq,rfl⟩ := appParts e
    exact ⟨eq.symm ▸ q,t,b⟩
  all_goals
    have eq := congrArg primHead e
    rw [headApp,headApp,headOp,headOp] at eq
    cases eq

theorem evalEq (h : EvalStack g w Γ (eqSTRef s A x y)) :
    plain w n (op2 (u := 0) (m := 0) .eqSTRef s A) ∧
    ((EvalStack g w Γ x ∧ plain w n y) ∨
      ((∃ t i C, Matches (loc t i C) x) ∧ plain w n x ∧ EvalStack g w Γ y)) := by
  rcases evalApp h with ⟨a,b⟩ | ⟨_,_,e,_⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,q,t,b⟩ | ⟨_,_,_,e,m,q,t⟩
  · obtain ⟨u,v⟩ := evalPartial (by intro e; cases e) a
    obtain ⟨l,r⟩ := plainApp.mp v
    exact ⟨l,.inl ⟨.focus r u,b⟩⟩
  · cases e
  · have eq := congrArg primHead e
    rw [headApp,headApp,headOp,headOp] at eq
    cases eq
  · obtain ⟨eq,rfl⟩ := appParts e
    exact ⟨eq.symm ▸ q,.inl ⟨t,b⟩⟩
  · obtain ⟨_,rfl⟩ := appParts e
    obtain ⟨l,r⟩ := plainApp.mp q
    exact ⟨l,.inr ⟨m,r,t⟩⟩

theorem evalBind (h : EvalStack g w Γ (bindM s A B x y)) :
    Scoped g w Γ ∧ plain w n (bindM s A B x y) := by
  have eq : primHead (tapp (op2 (u := 0) (m := 0) .bind s A) B) = some .bind :=
    (headTapp ..).trans (headOp ..)
  obtain ⟨a,b⟩ := ordinaryApp h (by simp [headApp,eq]) (by simp [headApp,eq])
    (by simp [headApp,eq])
  obtain ⟨a,c⟩ := ordinaryApp a (by simp [eq]) (by simp [eq]) (by simp [eq])
  obtain ⟨a,t⟩ := evalTapp a
  obtain ⟨u,v⟩ := evalOp2 a
  exact ⟨u,plainApp.mpr ⟨plainApp.mpr ⟨plainTapp.mpr ⟨v,t⟩,c⟩,b⟩⟩

end Languages.SystemFC.WithST
