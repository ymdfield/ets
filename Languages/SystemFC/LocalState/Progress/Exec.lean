import Languages.SystemFC.LocalState.Progress.Eval

/-! Paper proof §7.4. The induction conclusion for execution is a step or a bare `pure` at the
specified state type. An outer `bind` or cast can consume the latter. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Role
variable {g : WithPrelude source} {n l r : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {e x : Tm ops n 0 0} {s A : Ty ops n} {q : Co ops n 0} {h : Heap ops n 0 0}
  (wf : PreservationReq g) (good : ProgressReq g)
include wf good

/-- Once the target is known, both reading and writing an arbitrary term can take a step. -/
private theorem addressProgress (heap : HeapTyped g Γ r h)
    (ty : Holds g (.has (extendStore Γ r h.2.1) x (stref s A)))
    (state : Holds g (.coEq (extendStore Γ r h.2.1) q N (region (.live r)) s))
    (ev : Evaluates g w (extendStore Γ r h.2.1) x) :
    (Moves g w (exec n 0 0 Γ r) (h,getST s A x) ∧
      ∀ y, Moves g w (exec n 0 0 Γ r) (h,setST s A x y)) ∨
    Moves g w (eval n 0 0 (extendStore Γ r h.2.1)) x := by
  rcases refProgress wf good ty ev with ⟨ρ,i,B,m⟩|a
  · obtain ⟨rfl,lt,rfl⟩ := live_address wf good heap ty (joinOfCoEq wf good state).symm m
    let j : Fin h.1 := ⟨i,lt⟩
    left
    cases m with
    | bare =>
      obtain ⟨_,rfl,rfl⟩ := Base.binInj (locInv ty).1
      exact ⟨stMoves (.get _ _ _ h j Γ r),fun y => stMoves (.set _ _ _ h j Γ r y)⟩
    | cast γ =>
      obtain ⟨_,v,co⟩ := Base.castInv ty
      cases (locInv v).1
      exact ⟨stMoves (.castGet Γ r h j _ _ γ co),fun y => stMoves (.castSet Γ r h j _ _ γ y co)⟩
  · exact .inr a

private theorem actionProgress (ih : Smaller g w l) (lt : weight e ≤ l)
    (fresh : unused (extendStore Γ r h.2.1) w.length) (p : present w e)
    (heap : HeapTyped g Γ r h) (ty : Holds g (.has (extendStore Γ r h.2.1) e (st s A)))
    (state : Holds g (.coEq (extendStore Γ r h.2.1) q N (region (.live r)) s))
    (issued : plain w n q) (form : ActionForm e) : Executes g w Γ r h e s A := by
  have same := sameStateOf wf state
  cases form with
  | pure t B x =>
    obtain ⟨_,rfl,rfl⟩ := Base.binInj (retInv ty).1
    exact .inl ⟨x,rfl⟩
  | bind t B C x f =>
    obtain ⟨eq,b,_⟩ := bindInv ty
    obtain ⟨_,rfl,rfl⟩ := Base.binInj eq
    rw [bindM,weightApp,weightApp] at lt
    have u := (present_app.mp (present_app.mp p).1).2
    right
    rcases ih.2 (by omega) fresh u heap b state issued with ⟨z,rfl⟩|m
    · exact stMoves (.bindPure _ _ _ r Γ h _ B _ z f same)
    · exact m.under (.inr (.inl (.underBind _ _ _ r Γ s B A f same)))
  | new B t x =>
    obtain ⟨_,rfl,rfl⟩ := Base.binInj (newInv ty).1
    right
    by_cases eq : s = region (.live r)
    · subst s; exact stMoves (.newRef _ _ _ h Γ r B x)
    · exact ⟨_,.root (.inr (.newAtEqualState w h Γ r s B x q eq issued state))⟩
  | get t B x =>
    obtain ⟨eq,b⟩ := getInv ty
    obtain ⟨_,rfl,rfl⟩ := Base.binInj eq
    rw [weightGet] at lt
    right
    rcases addressProgress wf good heap b state
        (ih.1 lt fresh ((present_get ..).mp p) b) with ready|a
    · exact ready.1
    · exact a.under (.inr (.inl (.forceGet Γ r h s A same)))
  | set t B x y =>
    obtain ⟨eq,b,_⟩ := setInv ty
    obtain ⟨_,rfl,rfl⟩ := Base.binInj eq
    rw [weightSet] at lt
    right
    rcases addressProgress wf good heap b state
        (ih.1 lt fresh ((present_set ..).mp p) b) with ready|a
    · exact ready.2 y
    · exact a.under (.inr (.inl (.forceSet Γ r h _ B y same)))

theorem execProgress (ih : Smaller g w l) (lt : weight e ≤ l)
    (fresh : unused (extendStore Γ r h.2.1) w.length) (p : present w e)
    (heap : HeapTyped g Γ r h) (ty : Holds g (.has (extendStore Γ r h.2.1) e (st s A)))
    (state : Holds g (.coEq (extendStore Γ r h.2.1) q N (region (.live r)) s))
    (issued : plain w n q) : Executes g w Γ r h e s A := by
  rcases evalProgress wf good ih fresh p lt ty with v|⟨x,γ,rfl,v⟩|m
  · exact actionProgress wf good ih lt fresh p heap ty state issued (canonical v ty).actionForm
  · obtain ⟨_,a,co⟩ := Base.castInv ty
    obtain ⟨t,B,rfl⟩ := castBin wf good (canonical v a) (by intro i h; cases h) co
    obtain ⟨u,d,z⟩ := (present_cast ..).mp p
    have b := Base.coTrans state (Base.coSym (stateEq co))
    have safe : plain w n (trans q (sym (stateCo γ))) :=
      plainTrans issued (fun _ => plain_scope.mpr (fun _ =>
        plain_scope.mpr (staticPlain (x := γ) (fun h => h) (fun _ => id) z)))
    rw [weightCast] at lt
    right
    rcases ih.2 lt fresh u heap a b safe with ⟨y,rfl⟩|m
    · exact stMoves (.castPure _ _ _ h Γ r t B y γ s A co)
    · exact m.under (.inr (.inl (.underCast _ _ _ r Γ γ)))
  · exact .inr (m.under (.inr (.inl (.ordinary _ _ _ r Γ h))))

theorem smaller (w : World ops) (l : Nat) : Smaller g w l := by
  induction l with
  | zero =>
    constructor <;> intros <;> omega
  | succ l ih =>
    constructor
    · intro n Γ e T lt fresh p ty
      exact evalProgress wf good ih fresh p (Nat.le_of_lt_succ lt) ty
    · intro n Γ r h e s A q lt
      exact execProgress wf good ih (Nat.le_of_lt_succ lt)

theorem progress : Progress (WithST g) := by
  rintro ⟨w,x⟩ A ok
  obtain ⟨stack,t⟩ := ok_iff.mp ok
  have p : present w x := (present_stack stack).1
  have fresh : unused (Env.empty (E := ops)) w.length := by intro _ _ h; cases h
  have a := evalProgress wf good (smaller wf good w (weight x)) fresh p (Nat.le_refl _) t
  rcases or_assoc.mpr a with f|m
  · left
    apply IC.derives_facts.mpr
    have done : Derives finals ⟨.inl .top,x⟩ :=
      .apply (.inl ⟨_,⟨.inl ⟨.finished x,⟨rfl⟩⟩,rfl⟩⟩) (Fin.cases (evalFinal f) (fun i => nomatch i))
    exact done
  · exact .inr (m.under (.inl (.embed (.inl .observe))))

end Languages.SystemFC.WithST
