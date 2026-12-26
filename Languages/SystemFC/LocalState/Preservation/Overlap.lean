import Languages.SystemFC.LocalState.Preservation.FCRoot

/-! Competing paths in paper proof §6. The function side of reference matching, matched locations
and execution-only actions admit no ordinary evaluation step. No typing is required. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n : Nat} {Γ : Env ops n 0 0}
  {w v : World ops} {x y : Tm ops n 0 0} {s A : Ty ops n}

private def typeApplied : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,_⟩,.node (.inr (.inl .tapp)) _ => True
  | _,_ => False

private def isLoc : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,_⟩,.node (.inr (.inr (.inr (.loc ..)))) _ => True
  | _,_ => False

private def idle : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,_⟩,.node (.inr (.inl .app)) cs =>
    idle (cs true) ∧ (primHead (cs true) = some .bind ∨
      (typeApplied (cs true) ∧
        (primHead (cs true) = some .eqSTRef ∨ primHead (cs true) = some .writeSTRef)))
  | ⟨.tm,_⟩,.node (.inr (.inl .tapp)) cs => idle (cs true) ∧ primHead (cs true) ≠ none
  | ⟨.tm,_⟩,.node (.inr (.inl .castTm)) cs => idle (cs true) ∧ isLoc (cs true)
  | ⟨.tm,_⟩,.node (.inr (.inr (.inl (.op _)))) _
  | ⟨.tm,_⟩,.node (.inr (.inr (.inr (.loc ..)))) _
  | ⟨.tm,_⟩,.node (.inr (.inr (.inr .getST))) _
  | ⟨.tm,_⟩,.node (.inr (.inr (.inr .setST))) _ => True
  | _,_ => False
termination_by structural _ t => t

private theorem same {γ δ : V.Scope .tm} (t : (S).Term .tm γ) (e : γ = δ)
    (P : ∀ {i}, Tree (S).container i → Prop) : P (inScope t e) ↔ P t := by cases e; rfl

private theorem idleApp (f t : Tm ops n 0 0) :
    idle (app f t) ↔ idle f ∧ (primHead f = some .bind ∨
      typeApplied f ∧ (primHead f = some .eqSTRef ∨ primHead f = some .writeSTRef)) := by
  exact same f _ (fun t => idle t ∧ (primHead t = some .bind ∨
    typeApplied t ∧ (primHead t = some .eqSTRef ∨ primHead t = some .writeSTRef)))

private theorem idleTapp (f : Tm ops n 0 0) (A) :
    idle (tapp f A) ↔ idle f ∧ primHead f ≠ none :=
  and_congr (same _ _ idle) (not_congr (congrArg (· = none) (headTapp f A) |>.to_iff))
private theorem idleCast (f : Tm ops n 0 0) (q) :
    idle (castTm f q) ↔ idle f ∧ isLoc f := and_congr (same _ _ idle) (same _ _ isLoc)

private theorem activeTwo {p} (a : p ≠ Prim.bind) :
    ¬ idle (app (app (op2 p s A) x) y) := by
  intro h
  rcases (idleApp ..).mp h with ⟨_,e|⟨f,_⟩⟩
  · simp [headApp,headOp,a] at e
  · exact f

/-- Conditions for reconstructing outer frames. At execution positions they also hold when only
heap contents change. -/
def Active : ∀ i, ST.Config ops i → Prop
  | .inl (.eval _ 0 0 _),e => ¬ idle e
  | _,_ => True

theorem rootActive {i} {a b : ST.Config ops i}
    (s : (WithST g).dyn.root i (w,a) (v,b)) : Active i a := by
  rcases s with ⟨_,⟨s|e⟩|s|e⟩|s
  · rename_i k _ _ _
    cases k with
    | top | val => trivial
    | eval n u m Γ =>
      cases u <;> cases m <;> try trivial
      cases s <;> unfold Active <;> intro h <;> try exact h
      case sBeta => exact ((idleApp ..).mp h).1
      case sTBeta | sTPush => exact ((idleTapp ..).mp h).2 rfl
      case sTrans => exact ((idleCast ..).mp h).2
      case sPush =>
        rcases (idleApp ..).mp h with ⟨_,eq|⟨p,_⟩⟩
        · cases eq
        · exact p
  · cases e
  · rcases i with (_|⟨_,u,m,_⟩|_) | ⟨_⟩ <;> try trivial
    cases u <;> cases m <;> try trivial
    cases s <;> unfold Active
    case read =>
      intro h
      rcases (idleApp ..).mp h with ⟨_,e|⟨_,e|e⟩⟩ <;> rw [headOp] at e <;> cases e
    case write | compare | modify | modify' => exact activeTwo (by intro e; cases e)
    all_goals exact fun h => h
  · cases e
  · rcases i with (_|⟨_,u,m,_⟩|_) | ⟨_⟩ <;> try trivial
    cases u <;> cases m <;> try trivial
    cases s
    intro h
    rcases (idleApp ..).mp h with ⟨_,e|⟨_,e|e⟩⟩ <;> rw [headTapp] at e <;> cases e

theorem frameActive {i j} (f : Frames g i j) {x : ST.Config ops i}
    (a : Active i x) : Active j (act g f x) := by
  rcases f with ⟨f|e⟩|f|e
  · rcases f with _ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ |
      ⟨_,u,m,_,_⟩ | ⟨_,_,_,_,_,_,u,m,_,_,_⟩
    case observe => trivial
    all_goals cases u <;> cases m <;> try trivial
    case sAppCong.zero.zero => exact fun h => a ((idleApp ..).mp h).1
    case sTAppCong.zero.zero => exact fun h => a ((idleTapp ..).mp h).1
    case sCastCong.zero.zero => exact fun h => a ((idleCast ..).mp h).1
    all_goals exact fun h => h
  · cases e
  · rcases f with ⟨_,u,m,_,_⟩ | _ | _ | _ | @⟨_,u,m,_,_,_⟩ | @⟨_,u,m,_,_,_,_⟩ |
      _ | _ | @⟨_,u,m,_,_,_,_⟩ | @⟨_,u,m,_,_,_,_,_⟩ | @⟨_,u,m,_,_⟩
    all_goals try trivial
    all_goals cases u <;> cases m <;> try trivial
    case matchWrite.zero.zero | eqLeft.zero.zero | eqRight.zero.zero =>
      exact activeTwo (by intro e; cases e)
    case matchRead.zero.zero =>
      intro h
      rcases (idleApp ..).mp h with ⟨_,e|⟨_,e|e⟩⟩ <;> rw [headOp] at e <;> cases e
    all_goals exact fun h => h
  · cases e

private theorem idleOp (p) (s A : Ty ops n) :
    idle (op2 (m := 0) (u := 0) p s A) := by
  rw [op2,idleTapp,idleTapp,headTapp]
  exact ⟨⟨True.intro,by intro e; cases e⟩,by intro e; cases e⟩

theorem movingApp {t} (s : Active (eval n 0 0 Γ) x) (h : EvalStack g w Γ (app x t)) :
    EvalStack g w Γ x ∧ plain w n t := by
  have m : ¬ idle x := s
  rcases evalApp h with a|⟨_,_,rfl,_⟩|⟨_,_,_,rfl,_⟩|⟨_,_,_,rfl,_⟩|⟨_,_,_,rfl,_⟩
  · exact a
  · exact False.elim (m (idleOp ..))
  all_goals
    apply False.elim; apply m; rw [idleApp,headOp]
    exact ⟨idleOp ..,.inr ⟨True.intro,by simp⟩⟩

theorem noMatchActive {t i} (s : Active (eval n 0 0 Γ) x) (m : Matches (loc t i A) x) : False := by
  have h : ¬ idle x := s
  cases m
  · exact h True.intro
  · exact h ((idleCast ..).mpr ⟨True.intro,True.intro⟩)

theorem noBindActive {t B} (a : Active (eval n 0 0 Γ) (bindM s A B x t)) : False := by
  apply a
  simp only [bindM,idleApp,idleTapp,headApp,headTapp,headOp]
  exact ⟨⟨⟨idleOp ..,by simp⟩,.inl trivial⟩,.inl trivial⟩

end Languages.SystemFC.WithST
