import Languages.SystemFC.LocalState.Progress.Measure

/-! Term application in paper proof §7.3. Ordinary evaluation only requires matching a location,
regardless of whether its region is active. Comparison advances to the right only after
matching the left. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n l : Nat} {Γ : Env ops n 0 0} {w : World ops}
  {e x y : Tm ops n 0 0} {s A B : Ty ops n}

theorem valCon {a c d} (i) (ts : Fin a → Ty ops n) (gs : Fin c → Co ops n 0)
    (xs : Fin d → Tm ops n 0 0) : Val Γ (con i ts gs xs) :=
  .apply (.inl ⟨_,⟨.inl ⟨.vCon _ _ _ _ _ _ ts gs xs Γ i,⟨rfl⟩⟩,rfl⟩⟩) (fun j => nomatch j)

variable (wf : PreservationReq g) (good : ProgressReq g)
include wf good

theorem refProgress (ty : Holds g (.has Γ x (stref s A))) (ev : Evaluates g w Γ x) :
    (∃ r i B, Matches (loc r i B) x) ∨ Moves g w (eval n 0 0 Γ) x := by
  rcases ev with v|⟨t,q,rfl,v⟩|m
  · obtain ⟨_,_,_,rfl⟩ := (canonical v ty).location
    exact .inl ⟨_,_,_,.bare⟩
  · obtain ⟨_,a,co⟩ := Base.castInv ty
    have c := canonical v a
    obtain ⟨_,_,rfl⟩ := castBin wf good c (by intro i e; cases e) co
    obtain ⟨_,_,_,rfl⟩ := c.location
    exact .inl ⟨_,_,_,.cast q⟩
  · exact .inr m

private theorem readProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w (readSTRef s A x)) (lt : weight (readSTRef s A x) ≤ l)
    (ty : Holds g (.has Γ (readSTRef s A x) B)) : Evaluates g w Γ (readSTRef s A x) := by
  rw [readSTRef,weightApp] at lt
  have t := (readInv ty).2
  right; right
  rcases refProgress wf good t (ih.1 (by omega) fresh (present_app.mp p).2 t) with m|m
  · exact stMoves (.read Γ s A x m)
  · exact m.under (.inr (.inl (.matchRead Γ s A)))

private theorem writeProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w (writeSTRef s A x y)) (lt : weight (writeSTRef s A x y) ≤ l)
    (ty : Holds g (.has Γ (writeSTRef s A x y) B)) : Evaluates g w Γ (writeSTRef s A x y) := by
  rw [writeSTRef,weightApp,weightApp] at lt
  have t := (writeInv ty).2.1
  have u := (present_app.mp (present_app.mp p).1).2
  right; right
  rcases refProgress wf good t (ih.1 (by omega) fresh u t) with m|m
  · exact stMoves (.write Γ s A x y m)
  · exact m.under (.inr (.inl (.matchWrite Γ s A y)))

private theorem eqProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w (eqSTRef s A x y)) (lt : weight (eqSTRef s A x y) ≤ l)
    (ty : Holds g (.has Γ (eqSTRef s A x y) B)) : Evaluates g w Γ (eqSTRef s A x y) := by
  rw [eqSTRef,weightApp,weightApp] at lt
  obtain ⟨_,a,b⟩ := compareInv ty
  obtain ⟨u,v⟩ := present_app.mp p
  right; right
  rcases refProgress wf good a (ih.1 (by omega) fresh (present_app.mp u).2 a) with m|m
  · rcases refProgress wf good b (ih.1 (by omega) fresh v b) with h|h
    · obtain ⟨_,_,_,mx⟩ := m
      obtain ⟨_,_,_,my⟩ := h
      exact stMoves (.compare Γ s A x y _ _ _ _ _ _ mx my)
    · exact h.under (.inr (.inl (.eqRight Γ s A x m)))
  · exact m.under (.inr (.inl (.eqLeft Γ s A y)))

private theorem functionProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w (app e x)) (lt : weight (app e x) ≤ l)
    (ty : Holds g (.has Γ (app e x) B)) (f : FunctionForm e) : Evaluates g w Γ (app e x) := by
  cases f with
  | lam A t => exact fcMoves (.sBeta _ _ _ Γ A t x)
  | con i ts gs xs =>
    left
    have v := valCon (Γ := Γ) i ts gs (snoc xs x)
    unfold con at v ⊢
    rw [ofFn_snoc,List.foldl_append] at v; exact v
  | run A =>
    exact .inr (.inr ⟨_,.root (.inr (.enter w Γ A x fresh))⟩)
  | bind s A B =>
    exact .inl (.apply (.inr (.inl ⟨.partialBind _ _ _ Γ s A B x,⟨rfl⟩⟩)) (fun j => nomatch j))
  | partialBind s A B t =>
    exact .inl (.apply (.inr (.inl ⟨.bindV _ _ _ Γ s A B t x,⟨rfl⟩⟩)) (fun j => nomatch j))
  | op op s A ne nb =>
    cases op
    case runST => exact (ne rfl).elim
    case bind => exact (nb rfl).elim
    case pure => exact .inl (.apply (.inr (.inl ⟨.pureV _ _ _ Γ s A x,⟨rfl⟩⟩)) (fun j => nomatch j))
    case newSTRef => exact .inl (.apply (.inr (.inl ⟨.newV _ _ _ Γ s A x,⟨rfl⟩⟩)) (fun j => nomatch j))
    case readSTRef => exact readProgress wf good ih fresh p lt ty
    all_goals
      left
      refine .apply (.inr (.inl ⟨.partialRef _ _ _ Γ s A x _ ?_,⟨rfl⟩⟩)) (fun j => nomatch j)
      simp
  | partialRef s A t op which =>
    rcases which with rfl|rfl|rfl|rfl
    · exact writeProgress wf good ih fresh p lt ty
    · exact .inr (.inr (stMoves (.modify Γ s A t x)))
    · exact .inr (.inr (stMoves (.modify' Γ s A t x)))
    · exact eqProgress wf good ih fresh p lt ty

theorem appProgress (ih : Smaller g w l) (fresh : unused Γ w.length)
    (p : present w (app e x)) (lt : weight (app e x) ≤ l)
    (ty : Holds g (.has Γ (app e x) B)) : Evaluates g w Γ (app e x) := by
  obtain ⟨_,f,_⟩ := Base.appInv ty
  have small : weight e < l := by rw [weightApp] at lt; omega
  rcases ih.1 small fresh (present_app.mp p).1 f with v|⟨t,q,rfl,v⟩|m
  · exact functionProgress wf good ih fresh p lt ty (canonical v f).functionForm
  · obtain ⟨_,a,co⟩ := Base.castInv f
    obtain ⟨C,D,rfl⟩ := castBin wf good (canonical v a) (by intro i e; cases e) co
    exact fcMoves (.sPush _ _ _ Γ t q x C D ⟨v,a⟩)
  · exact .inr (.inr (m.under (.inl (.embed (.inl (.sAppCong _ _ _ Γ x))))))

end Languages.SystemFC.WithST
