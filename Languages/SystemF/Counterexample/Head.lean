import Languages.SystemF.Observation.Unit

/-! The observation type of `WithFix` is Church-encoded Unit. Once evaluation reaches a
function-typed hole, completing the observation requires applying the function. Type
abstractions are themselves values. -/
namespace Languages.SystemF.WithFix
open ETS ETS.Binding
local notation "T" => Closed Fix.ops
local notation "Step" => WithFix.dyn.Step ()
local notation "Val" => WithFix.dyn.Final ()
local notation "Done" => WithFix.dyn.Converges ()

abbrev F := arr U U
def loop (A : Ty Fix.ops 0) : T := app (tapp Fix.fix A) (lam A (var 0))
def delayed : T := lam U (app (tapp Fix.fix U) (lam U (var 1)))

private theorem fixTy {m} (Γ : Env Fix.ops 0 m) (A : Ty Fix.ops 0) :
    parts.Has Γ (tapp Fix.fix A) (arr (arr A A) A) := by
  have t := parts.tappTy (fix_typed Γ) A
  rw [tapp_fix_inv t] at t
  exact t

theorem loop_typed (A) : OK WithFix () (loop A) A :=
  parts.appTy (fixTy Fin.elim0 A) (parts.lamTy (parts.varTy (snoc Fin.elim0 A) 0))

theorem delayed_typed : OK WithFix () delayed F :=
  parts.lamTy (parts.appTy (fixTy (snoc Fin.elim0 U) U)
    (parts.lamTy (parts.varTy (snoc (snoc Fin.elim0 U) U) 1)))

private def Diverges (x : T) := ∃ y, WithFix.dyn.Steps () x y ∧ WithFix.dyn.Cycles () y

private theorem Diverges.under {x} (h : Diverges x) (f : Frame Fix.ops) : Diverges (fill f x) := by
  obtain ⟨_,s,c⟩ := h
  exact ⟨_,s.under (D := WithFix.dyn) (j := ()) (.inl f),c.under (D := WithFix.dyn) (j := ()) (.inl f)⟩

private def Bottom (e : T) := ∀ x, Diverges (app e x)

private theorem cycles (A) : WithFix.dyn.Cycles () (loop A) :=
  ⟨_,.root (.inr (.unfoldFix A (lam A (var 0)))),.cons (.root (.inl
    (.beta A (var 0) (loop A)))) .refl⟩

private theorem bottom_loop : Bottom (loop F) :=
  fun x => Diverges.under ⟨_,.refl,cycles F⟩ (.appC x)

private theorem bottom_delayed : Bottom delayed := by
  intro x
  refine ⟨_,.cons (.root (.inl (.beta U _ x))) ?_,cycles U⟩
  erw [parts.subst_app,parts.subst_tapp,parts.subst_lam,parts.subst_id]
  have e : subst tvar (fun _ : Fin 1 => x) Fix.fix = Fix.fix := by
    apply congrArg (Tree.node _); funext j; cases j
  rw [e,addCases_one]
  exact .refl

variable {m : Nat}
private abbrev close (v : T) (e : Tm Fix.ops 0 m) := subst tvar (fun _ => v) e
private theorem close_app (v : T) (f x : Tm Fix.ops 0 m) :
    close v (app f x) = app (close v f) (close v x) := parts.subst_app _ _ _ _
private theorem close_tapp (v : T) (f : Tm Fix.ops 0 m) (A) :
    close v (tapp f A) = tapp (close v f) A := by
  unfold close; rw [parts.subst_tapp,parts.subst_id]

private def Head (Γ : Env Fix.ops 0 m) (e : Tm Fix.ops 0 m) (A : Ty Fix.ops 0) :=
  (∃ B b, e = lam B b) ∨ (∃ b, e = tabs b) ∨ e = Fix.fix ∨ (∃ B, e = tapp Fix.fix B) ∨
  (A = F ∧ ∀ v, close v e = v) ∨ (∀ v, Bottom v → Diverges (close v e)) ∨
  ∃ d, parts.Has Γ d A ∧ ∀ v, Step (close v e) (close v d)

private def Check : ∀ {n m}, Env Fix.ops n m → Tm Fix.ops n m → Ty Fix.ops n → Prop
  | 0, _, Γ, e, A => (∀ i, Γ i = F) → parts.Has Γ e A → Head Γ e A
  | _+1, _, _, _, _ => True

private theorem classify (Γ : Env Fix.ops 0 m) (e A) : Check Γ e A := by
  intro same ty
  let N (f : Tm Fix.ops 0 m) (B : Ty Fix.ops 0) :=
    (B = F ∧ ∀ v, close v f = v) ∨ ∀ v, Bottom v → Diverges (close v f)
  have demand := openHead ty N (fun i => .inr (.inl ⟨same i,fun _ => rfl⟩))
  have h := demand (by
    rintro f B C x (⟨_,v⟩ | div)
    · right; intro a bot; rw [close_app,v]; exact bot _
    · right; intro a bot; rw [close_app]; exact (div a bot).under (.appC _)) (by
    rintro f C B (⟨bad,_⟩ | div)
    · cases (Tree.node.inj bad).1
    · right; intro v bot; rw [close_tapp]; exact (div v bot).under (.tappC _))
  rcases h with (l | t | fix | inst | ⟨_,j,_⟩ | ⟨d,td,step,_⟩) | neutral
  · exact .inl l
  · exact .inr (.inl t)
  · exact .inr (.inr (.inl fix))
  · exact .inr (.inr (.inr (.inl inst)))
  · exact Fin.elim0 j
  · right; right; right; right; right; right
    exact ⟨d,td,fun v => step tvar (fun _ => v)⟩
  · right; right; right; right
    exact neutral.imp_right Or.inl

private theorem advance {C : Tm Fix.ops 0 1} (ty : parts.Has (fun _ => F) C U)
    {p} (hp : Bottom p) (h : Done (close p C)) :
    (∀ v, Val (close v C)) ∨
    ∃ d : Tm Fix.ops 0 1, parts.Has (fun _ => F) d U ∧ ∀ v, Step (close v C) (close v d) := by
  have fix (v) : close (m := 1) v Fix.fix = Fix.fix := by
    apply congrArg (Tree.node _); funext i; cases i
  rcases classify (fun _ => F) C U (fun _ => rfl) ty with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ |
      ⟨bad,_⟩ | div | next
  · left; intro v; unfold close; rw [parts.subst_lam]
    exact val_iff.mpr (.inl (.inl ⟨_,_,rfl⟩))
  · left; intro v; unfold close; rw [parts.subst_tabs]
    exact val_iff.mpr (.inl (.inr ⟨_,rfl⟩))
  · exact .inl fun v => val_iff.mpr (.inr (.inl (fix v)))
  · left; intro v; rw [close_tapp,fix]
    exact val_iff.mpr (.inr (.inr ⟨_,rfl⟩))
  · cases (Tree.node.inj bad).1
  · obtain ⟨_,s,c⟩ := div p hp
    have det : ∀ {a b c}, Step a b → Step a c → b = c := fun s t => unique s t
    exact False.elim (c.diverges det stop ((s.converges_iff det stop).mp h))
  · exact .inr next

private theorem transfer {p : T} (hp : Bottom p) (q : T)
    {C : Tm Fix.ops 0 1} (ty : parts.Has (fun _ => F) C U)
    (h : Done (close p C)) : Done (close q C) := by
  refine Dynamics.Converges.induct (D := WithFix.dyn) (i := ())
    (P := fun x => ∀ {c : Tm Fix.ops 0 1}, parts.Has (fun _ => F) c U → close p c = x →
      Done (close q c)) (fun s t => unique s t) stop ?_ h ty rfl
  rintro _ conv ih c tc rfl
  rcases advance tc hp conv with val | ⟨d,td,step⟩
  · exact ⟨_,.refl,val q⟩
  · obtain ⟨_,t,w⟩ := ih (step p) .refl td rfl
    exact ⟨_,.cons (step q) t,w⟩

/-- At observation type `∀α. α → α`, divergence at function type is indistinguishable from
divergence on application. -/
theorem head_equiv : Contextual F (loop F) delayed := by
  intro C ty
  exact ⟨transfer bottom_loop _ ty,transfer bottom_delayed _ ty⟩

end Languages.SystemF.WithFix
