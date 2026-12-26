import Languages.SystemF.LocalState.Operations

/-! Restriction on old terms for Corollary 4. Trace evaluation with both free variables set to
`()`. In an erased old term, demanding a head variable either ends computation or applies that
variable as a function and gets stuck. Successful evaluation therefore cannot demand both
variables in turn. -/
namespace Languages.SystemF.WithST.Old
open ETS ETS.Binding ST.Erased
local notation "ap" => Untyped.app
local notation "sub" => Untyped.subst
local notation "one" => op ST.Prim.unitVal
local notation "Step" => WithST.dyn.Step Mode.eval
local notation "ι" => Signature.extendRight ST.ops

private inductive Pure : ∀ {m}, Term m → Prop where
  | var {m : Nat} (i : Fin m) : Pure (Untyped.var i)
  | lam {m : Nat} {b : Term (m+1)} : Pure b → Pure (Untyped.lam b)
  | app {m : Nat} {f x : Term m} : Pure f → Pure x → Pure (ap f x)
  | fix {m : Nat} : Pure (m := m) Fix.erased

variable {m k : Nat} {e : Term m}

private theorem pure_compile {n} {Γ : Env Fix.ops n m} {q A}
    (h : WithFix.parts.Has Γ q A) : Pure (compile (ι q)) := by
  refine WithFix.parts.induct (P := fun _ x _ => Pure (compile (ι x))) ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro _ ⟨_,_,_,⟨rfl⟩⟩ _ _; exact .fix
  · exact fun _ i => .var i
  · exact fun _ _ _ _ t => .lam t
  · exact fun _ _ _ _ _ _ f a => .app f a
  · exact fun _ _ _ t => t
  · exact fun _ _ _ _ t => t

private theorem Pure.parallel : Untyped.Parallel (E := target) (fun x _ => Pure x) := by
  intro P point up m k x y σ τ t h
  clear y
  induction t generalizing k with
  | var i => exact point h i
  | fix => rw [sub_fix]; exact .fix
  | app _ _ ih ia => rw [subst_app]; exact .app (ih h) (ia h)
  | lam _ ih => rw [Untyped.subst_lam]; exact .lam (ih (up h))

private theorem Pure.subst (t : Pure e) {σ : Fin m → Term k} (h : ∀ i, Pure (σ i)) :
    Pure (sub σ e) :=
  parallel.substitute (y := e) (τ := σ) (fun i => .var i) t h

private theorem unit_stuck {n x y} (s : Step (n,ap one x) y) : False := by
  have r := Demand.root_of_step s (by intro p h; cases h)
  generalize eq : ap one x = e at r
  rcases r with ⟨a | a⟩ | a <;> cases a <;> cases congrArg Demand.form eq

private abbrev close (e : Term m) : Expr := sub (fun _ => one) e

/-- A step on the closed side yields a step independent of both variable substitutions. -/
private theorem uniform (h : Pure e) :
    (∃ i, e = Untyped.var i) ∨ (∃ b, e = Untyped.lam b ∧ Pure b) ∨ e = Fix.erased ∨
    (Demand.value (close e) = false ∧ ∀ {n y}, Step (n,close e) y →
      ∃ a, Pure a ∧ y = (n,close a) ∧ ∀ σ : Fin m → Expr, Step (n,sub σ e) (n,sub σ a)) := by
  induction h with
  | var i => exact .inl ⟨i,rfl⟩
  | lam t => exact .inr (.inl ⟨_,rfl,t⟩)
  | fix => exact .inr (.inr (.inl rfl))
  | @app m f x hf hx ih _ =>
    right; right; right
    unfold close at *
    rw [subst_app]
    rcases ih with ⟨i,rfl⟩ | ⟨b,rfl,hb⟩ | rfl | ⟨no,next⟩
    · exact ⟨rfl,fun s => False.elim (unit_stuck s)⟩
    · rw [Untyped.subst_lam]
      refine ⟨rfl,?_⟩
      intro n y s
      have t : Pure (sub (snoc Untyped.var x) b) := by
        apply hb.subst
        intro i; cases i using Fin.lastCases with
        | last => rw [snoc_last]; exact hx
        | cast j => rw [snoc_castSucc]; exact .var j
      refine ⟨_,t,?_,?_⟩
      · rw [← Untyped.close_beta]; exact step_unique s (Local.beta _ _ _)
      · intro σ; rw [subst_app,Untyped.subst_lam,← Untyped.close_beta]; exact Local.beta _ _ _
    · rw [sub_fix]
      refine ⟨rfl,?_⟩
      intro n y s
      refine ⟨_,Pure.app hx (.app .fix hx),?_,?_⟩
      · rw [subst_app,subst_app,sub_fix]
        exact step_unique s (.root (.inl (.embed (i := ()) (.inr (.unfoldFix _ _)))))
      · intro σ; simp only [subst_app,sub_fix]
        exact .root (.inl (.embed (i := ()) (.inr (.unfoldFix _ _))))
    · refine ⟨Demand.app_not_value no _,?_⟩
      intro n y s
      have tick := Demand.tick_of_step s
      obtain ⟨z,u,rfl⟩ := Demand.invert (i := .eval) (j := .eval) (x := (n,close f))
        (Demand.functionFrame (close x)) tick no
      obtain ⟨a,t,rfl,step⟩ := next u.step
      refine ⟨_,Pure.app t hx,?_,?_⟩
      · rw [subst_app]; rfl
      · intro σ; rw [subst_app,subst_app]
        exact .under (D := WithST.dyn) (i := .eval) (Demand.functionFrame (sub σ x)) (step σ)

private theorem survives (σ τ : Fin m → Expr) (cover : ∀ i, σ i = one ∨ τ i = one)
    {z : State} (conv : WithST.dyn.Converges .eval z) :
    ∀ {e : Term m}, Pure e → z.2 = close e →
      Converges z.1 (sub σ e) ∨ Converges z.1 (sub τ e) := by
  refine Dynamics.Converges.induct (D := WithST.dyn) (i := .eval)
    (P := fun z => ∀ {e : Term m}, Pure e → z.2 = close e →
      Converges z.1 (sub σ e) ∨ Converges z.1 (sub τ e)) step_unique
    (fun v s => Demand.halt_of_ready (i := .eval) (Demand.final_value v) ⟨_,s⟩) ?_ ?_ conv
  · rintro z v e h eq
    rcases uniform h with ⟨i,rfl⟩ | ⟨b,rfl,_⟩ | rfl | ⟨no,_⟩
    · change Converges _ (σ i) ∨ Converges _ (τ i)
      rcases cover i with a | a
      · rw [a]; exact .inl ⟨_,.refl,Demand.value_final rfl⟩
      · rw [a]; exact .inr ⟨_,.refl,Demand.value_final rfl⟩
    · rw [Untyped.subst_lam]; exact .inl ⟨_,.refl,Demand.value_final rfl⟩
    · rw [sub_fix]; exact .inl ⟨_,.refl,Demand.value_final rfl⟩
    · have yes : Demand.value z.2 = true := Demand.final_value v
      rw [eq,no] at yes; contradiction
  · intro z y s ih e h eq
    obtain ⟨n,x⟩ := z
    change x = close e at eq
    subst x
    have no (val : Demand.value (close e) = true) : False :=
      Demand.halt_of_ready (i := .eval) (x := (n,close e)) val ⟨_,s⟩
    rcases uniform h with ⟨i,rfl⟩ | ⟨b,rfl,_⟩ | rfl | ⟨_,next⟩
    · exact False.elim (no rfl)
    · apply False.elim; apply no; unfold close; rw [Untyped.subst_lam]; rfl
    · apply False.elim; apply no; unfold close; rw [sub_fix]; rfl
    · obtain ⟨a,t,rfl,u⟩ := next s
      rcases ih _ .refl t rfl with ⟨_,l,hv⟩ | ⟨_,l,hv⟩
      · exact .inl ⟨_,.cons (u σ) l,hv⟩
      · exact .inr ⟨_,.cons (u τ) l,hv⟩

theorem one_survives {q A} (h : OK WithFix () q A) (x : Expr)
    (c : Converges 0 (ap (ap (compile (ι q)) one) one)) :
    Converges 0 (ap (ap (compile (ι q)) x) one) ∨
    Converges 0 (ap (ap (compile (ι q)) one) x) := by
  let σ : Fin 2 → Expr := fun i => if i = 0 then x else one
  let τ : Fin 2 → Expr := fun i => if i = 0 then one else x
  have cover : ∀ i, σ i = one ∨ τ i = one := by intro i; unfold σ τ; split <;> simp
  have t : Pure (lift 2 (compile (ι q))) := (pure_compile h).subst (fun i => nomatch i)
  have a := survives σ τ cover (z := (0,_)) c (Pure.app (.app t (.var 0)) (.var 1))
  simp only [close,subst_app,sub_lift,lift_zero] at a
  exact a rfl

end Languages.SystemF.WithST.Old
