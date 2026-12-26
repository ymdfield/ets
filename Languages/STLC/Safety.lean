import Languages.STLC.Substitution

/-!
Conditions on extension typing rules and the progress and preservation results provable by the
base. Application to a suitably typed argument also covers extension values of base function
type. Lambda applications β-reduce immediately; partial applications in the extension may be
values.
-/
namespace Languages.STLC
open ETS
open ETS.Binding (snoc snoc_last)

namespace Parts
variable (S : Parts)

def Foreign : Judgment S.E → Prop
  | .has _ t _ => Tree.isExtra t

abbrev Inversion :=
  IC.Cases S.rules S.extra.rules (fun j => S.Foreign j ∨ IC.Last S.rules (host S.E).rules j)

structure Compatible : Prop where
  ren : S.Cases S.Renaming
  sub : S.Cases S.Substitution
  inv : S.Inversion

variable {m : Nat} {Γ : Env S.E m} {e x : Tm S.E m} {A B : Ty S.E}

theorem app_inv (inv : S.Inversion) (h : S.Has Γ (app e x) B) :
    ∃ A, S.Has Γ e (arr A B) ∧ S.Has Γ x A := by
  obtain ⟨⟨r, eq⟩, ps⟩ := IC.invert (foreign := S.Foreign) inv h (fun h => h)
  cases r <;> obtain ⟨eq⟩ := eq <;> obtain ⟨rfl, heq, teq, aeq⟩ := Judgment.has.inj eq <;> cases heq <;> cases aeq
  all_goals
    have s := Tree.node.inj (eq_of_heq teq)
    cases s.1
  have c := eq_of_heq s.2
  cases congrFun c true
  cases congrFun c false
  exact ⟨_, ps (0 : Fin 2), ps (1 : Fin 2)⟩

theorem lam_inv (inv : S.Inversion) {b} (h : S.Has Γ (lam A b) B) :
    ∃ C, B = arr A C ∧ S.Has (snoc Γ A) b C := by
  obtain ⟨⟨r, eq⟩, ps⟩ := IC.invert (foreign := S.Foreign) inv h (fun h => h)
  cases r <;> obtain ⟨eq⟩ := eq <;> obtain ⟨rfl, heq, teq, aeq⟩ := Judgment.has.inj eq <;> cases heq <;> cases aeq
  all_goals
    have s := Tree.node.inj (eq_of_heq teq)
    cases s.1
  have c := eq_of_heq s.2
  cases congrFun c true
  cases congrFun c false
  exact ⟨_, rfl, ps (0 : Fin 1)⟩

variable (D : Evaluation (Tm S.E 0))

structure Includes : Prop where
  lamV : ∀ A b, D.final (lam A b)
  beta : ∀ A b x, D.step (app (lam A b) x) (subst (fun _ => x) b)
  appC : ∀ f d x, D.step f d → D.step (app f x) (app d x)

inductive Elim (Γ : Env S.E 0) : Tm S.E 0 → Ty S.E → Tm S.E 0 → Ty S.E → Prop where
  | apply {f x A B} : S.Has Γ x A → Elim Γ f (arr A B) (app f x) B

def Ready : ∀ {m}, Env S.E m → Tm S.E m → Ty S.E → Prop
  | 0, Γ, t, T => D.Ready (S.Elim Γ) t T
  | _ + 1, _, _, _ => True

theorem progress (incl : S.Includes D) (ext : S.Cases (S.Ready D)) :
    ∀ t T, S.Has Fin.elim0 t T → D.final t ∨ ∃ d, D.step t d := by
  intro t T h
  have ready : S.Ready D Fin.elim0 t T := by
    refine S.induct (P := S.Ready D) ext ?_ ?_ ?_ h
    · intro m Γ i
      cases m
      · exact Fin.elim0 i
      · trivial
    · intro m Γ A b B _
      cases m
      · refine Evaluation.Ready.value (use := S.Elim Γ) (a := arr A B) (incl.lamV A b) ?_
        intro y U op
        generalize hT : arr A B = T at op
        cases op
        exact ⟨_, incl.beta A b _⟩
      · trivial
    · intro m Γ f x A B u ih _
      cases m with
      | succ => trivial
      | zero =>
        exact Evaluation.Ready.eliminate ih (.apply u) (fun d step => ⟨_, incl.appC f d x step⟩)
  exact Evaluation.Ready.progress ready

def Preserves (t d : Tm S.E 0) := ∀ A, S.Has Fin.elim0 t A → S.Has Fin.elim0 d A

theorem beta (ok : S.Compatible) (A b x) :
    S.Preserves (app (lam A b) x) (subst (fun _ => x) b) := by
  intro T h
  obtain ⟨B, f, u⟩ := S.app_inv ok.inv h
  obtain ⟨C, eq, body⟩ := S.lam_inv ok.inv f
  have args := eq_of_heq (Tree.node.inj eq).2
  cases congrFun args true
  cases congrFun args false
  apply S.subst_has ok.ren ok.sub body Fin.elim0 (fun _ => x)
  intro i
  have : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  subst i
  rw [snoc_last]
  exact u

theorem appC (inv : S.Inversion) (x) {f d} (ih : S.Preserves f d) :
    S.Preserves (app f x) (app d x) := by
  intro T h
  obtain ⟨A, fn, u⟩ := S.app_inv inv h
  exact S.appTy (ih _ fn) u

abbrev lang := assemble S.E S.extra

/-- Derive both propositions for the composition from proofs for each extension rule. -/
theorem compose (ok : S.Compatible) (ready : S.Cases (S.Ready (.start S.lang)))
    (roots : Guarantees.Roots S.lang
      (S.extra.root (Derives S.rules) S.lang.dyn.Final S.lang.dyn.Frame S.lang.dyn.fill))
    (frames : Guarantees.Frames S.lang
      (F := S.extra.Frame (Derives S.rules) S.lang.dyn.Final)
      (S.extra.fill (Derives S.rules) S.lang.dyn.Final)) :
    Progress S.lang ∧ Preservation S.lang := by
  have incl : S.Includes (.start S.lang) :=
    ⟨fun A b => .apply (.inl ⟨⟨A,b,rfl⟩⟩) (fun p => nomatch p),
     fun A b x => .root (.inl (.beta A b x)),
     fun f d x h => Dynamics.Step.under (D := S.lang.dyn) (i := ()) (j := ()) (c := f) (d := d) (.inl (.appC x)) h⟩
  refine Guarantees.compose (L := S.lang) (S.progress _ incl ready) ?_ ?_
  · rintro i t d (r | r)
    · cases r with
      | beta A b x => exact S.beta ok A b x
    · exact roots (i := i) r
  · rintro i j (f | f) t d step ih
    · cases f with
      | appC x => exact S.appC ok.inv x ih
    · exact frames (i := i) (j := j) f step ih

end Parts

namespace Base
abbrev parts : Parts := ⟨.empty _, .empty⟩

theorem guarantees : Progress Base ∧ Preservation Base :=
  parts.compose ⟨IC.Cases.empty, IC.Cases.empty, IC.Cases.empty⟩ IC.Cases.empty
    (fun {_ _ _} h => False.elim h) (fun {_ _} f => nomatch f)

theorem progress : Progress Base := guarantees.1
theorem preservation : Preservation Base := guarantees.2
theorem soundness : Soundness Base := soundness_of Base progress preservation
end Base
end Languages.STLC
