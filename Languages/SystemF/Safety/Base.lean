import Languages.SystemF.Substitution

/-!
Handle term application at function types and type application at universal types even for
extension values. Preservation applies the same simultaneous substitution lemma to both base
β-rules.
-/
namespace Languages.SystemF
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

variable {n m : Nat} {Γ : Env S.E n m} {e x : Tm S.E n m} {A B : Ty S.E n}

/-- Additional rules sharing an outermost constructor with the base must also recover the base
rule premises. -/
local macro "invert_typing " kit:ident inv:ident h:ident " into " ps:ident children:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨r, eq⟩, prem⟩ := IC.invert (foreign := Foreign $kit) $inv $h (fun z => z)
    cases r <;> obtain ⟨eq⟩ := eq <;> obtain ⟨ne, me, heq, teq, aeq⟩ := Judgment.has.inj eq
    all_goals
      cases ne
      cases me
      cases heq
      cases aeq
      have s := Tree.node.inj (eq_of_heq teq)
      cases s.1
    have $ps := prem
    have $children := eq_of_heq s.2))

theorem app_inv (inv : S.Inversion) (h : S.Has Γ (app e x) B) :
    ∃ A, S.Has Γ e (arr A B) ∧ S.Has Γ x A := by
  invert_typing S inv h into ps c
  cases congrFun c true
  cases congrFun c false
  exact ⟨_, ps (0 : Fin 2), ps (1 : Fin 2)⟩

theorem lam_inv (inv : S.Inversion) {b} (h : S.Has Γ (lam A b) B) :
    ∃ C, B = arr A C ∧ S.Has (snoc Γ A) b C := by
  invert_typing S inv h into ps c
  cases congrFun c true
  cases congrFun c false
  exact ⟨_, rfl, ps (0 : Fin 1)⟩

theorem tapp_inv (inv : S.Inversion) (h : S.Has Γ (tapp e A) B) :
    ∃ C, B = S.inst C A ∧ S.Has Γ e (all C) := by
  invert_typing S inv h into ps c
  cases congrFun c true
  cases congrFun c false
  exact ⟨_, rfl, ps (0 : Fin 1)⟩

theorem tabs_inv (inv : S.Inversion) {b} (h : S.Has Γ (tabs b) B) :
    ∃ C, B = all C ∧ S.Has (S.weaken Γ) b C := by
  invert_typing S inv h into ps c
  cases congrFun c ()
  exact ⟨_, rfl, ps (0 : Fin 1)⟩

theorem beta_inv (inv : S.Inversion) {b} (h : S.Has Γ (app (lam A b) x) B) :
    S.Has (snoc Γ A) b B ∧ S.Has Γ x A := by
  obtain ⟨_, f, u⟩ := S.app_inv inv h
  obtain ⟨_, eq, body⟩ := S.lam_inv inv f
  have args := eq_of_heq (Tree.node.inj eq).2
  cases congrFun args true
  cases congrFun args false
  exact ⟨body,u⟩

theorem typeBeta_inv (inv : S.Inversion) {b} (h : S.Has Γ (tapp (tabs b) A) B) :
    ∃ C, B = S.inst C A ∧ S.Has (S.weaken Γ) b C := by
  obtain ⟨C, rfl, f⟩ := S.tapp_inv inv h
  obtain ⟨_, eq, body⟩ := S.tabs_inv inv f
  cases congrFun (eq_of_heq (Tree.node.inj eq).2) ()
  exact ⟨C,rfl,body⟩

variable (D : Evaluation (Tm S.E 0 0))

structure Includes : Prop where
  lamV : ∀ A b, D.final (lam A b)
  tabsV : ∀ b, D.final (tabs b)
  beta : ∀ A b x, D.step (app (lam A b) x) (subst tvar (fun _ => x) b)
  typeBeta : ∀ b A, D.step (tapp (tabs b) A) (subst (snoc tvar A) Fin.elim0 b)
  appC : ∀ f d x, D.step f d → D.step (app f x) (app d x)
  tappC : ∀ e d A, D.step e d → D.step (tapp e A) (tapp d A)

inductive Elim (Γ : Env S.E 0 0) : Tm S.E 0 0 → Ty S.E 0 → Tm S.E 0 0 → Ty S.E 0 → Prop where
  | apply {f x A B} : S.Has Γ x A → Elim Γ f (arr A B) (app f x) B
  | inst {e C} (A) : Elim Γ e (all C) (tapp e A) (S.inst C A)

def Ready : ∀ {n m}, Env S.E n m → Tm S.E n m → Ty S.E n → Prop
  | 0, 0, Γ, t, T => D.Ready (S.Elim Γ) t T
  | _, _, _, _, _ => True

theorem progress (incl : S.Includes D) (ext : S.Cases (S.Ready D)) :
    ∀ t T, S.Has Fin.elim0 t T → D.final t ∨ ∃ d, D.step t d := by
  intro t T h
  have ready : S.Ready D Fin.elim0 t T := by
    refine S.induct (P := S.Ready D) ext ?_ ?_ ?_ ?_ ?_ h
    · intro n m Γ i
      cases m
      · exact Fin.elim0 i
      · cases n <;> trivial
    · intro n m Γ A b B _
      cases n <;> cases m <;> try trivial
      refine Evaluation.Ready.value (use := S.Elim Γ) (a := arr A B) (incl.lamV A b) ?_
      intro y U op
      generalize hT : arr A B = T at op
      cases op with
      | apply => exact ⟨_, incl.beta A b _⟩
      | inst => cases Sum.inl.inj (Sum.inr.inj (Tree.node.inj hT).1)
    · intro n m Γ f x A B u ih _
      cases n <;> cases m <;> try trivial
      exact Evaluation.Ready.eliminate ih (.apply u) (fun d step => ⟨_, incl.appC f d x step⟩)
    · intro n m Γ b C _
      cases n <;> cases m <;> try trivial
      refine Evaluation.Ready.value (use := S.Elim Γ) (a := all C) (incl.tabsV b) ?_
      intro y U op
      generalize hT : all C = T at op
      cases op with
      | apply => cases Sum.inl.inj (Sum.inr.inj (Tree.node.inj hT).1)
      | inst => exact ⟨_, incl.typeBeta b _⟩
    · intro n m Γ e B C ih
      cases n <;> cases m <;> try trivial
      exact Evaluation.Ready.eliminate ih (.inst B) (fun d step => ⟨_, incl.tappC e d B step⟩)
  exact Evaluation.Ready.progress ready

def Preserves (t d : Tm S.E 0 0) := ∀ A, S.Has Fin.elim0 t A → S.Has Fin.elim0 d A

theorem beta (ok : S.Compatible) (A b x) :
    S.Preserves (app (lam A b) x) (subst tvar (fun _ => x) b) := by
  intro T h
  obtain ⟨body,u⟩ := S.beta_inv ok.inv h
  have eq : snoc var x = fun _ => x := by
    funext i; obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact snoc_last _ _
  rw [← eq]
  exact S.subst_last ok.ren ok.sub body u

theorem typeBeta (ok : S.Compatible) (b A) :
    S.Preserves (tapp (tabs b) A) (subst (snoc tvar A) Fin.elim0 b) := by
  intro T h
  obtain ⟨_,rfl,body⟩ := S.typeBeta_inv ok.inv h
  exact S.subst_has ok.ren ok.sub body Fin.elim0 (snoc tvar A) Fin.elim0 (fun i => Fin.elim0 i)

theorem appC (inv : S.Inversion) (x) {f d} (ih : S.Preserves f d) :
    S.Preserves (app f x) (app d x) := by
  intro T h
  obtain ⟨A, fn, u⟩ := S.app_inv inv h
  exact S.appTy (ih _ fn) u

theorem tappC (inv : S.Inversion) (A) {e d} (ih : S.Preserves e d) :
    S.Preserves (tapp e A) (tapp d A) := by
  intro T h
  obtain ⟨C, rfl, f⟩ := S.tapp_inv inv h
  exact S.tappTy (ih _ f) A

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
    ⟨fun A b => .apply (.inl ⟨.inl ⟨A,b,rfl⟩⟩) (fun p => nomatch p),
     fun b => .apply (.inl ⟨.inr ⟨b,rfl⟩⟩) (fun p => nomatch p),
     fun A b x => .root (.inl (.beta A b x)),
     fun b A => .root (.inl (.typeBeta b A)),
     fun f d x h => Dynamics.Step.under (D := S.lang.dyn) (i := ()) (j := ()) (c := f) (d := d) (.inl (.appC x)) h,
     fun e d A h => Dynamics.Step.under (D := S.lang.dyn) (i := ()) (j := ()) (c := e) (d := d) (.inl (.tappC A)) h⟩
  refine Guarantees.compose (L := S.lang) (S.progress _ incl ready) ?_ ?_
  · rintro i t d (r | r)
    · cases r with
      | beta A b x => exact S.beta ok A b x
      | typeBeta b A => exact S.typeBeta ok b A
    · exact roots (i := i) r
  · rintro i j (f | f) t d step ih
    · cases f with
      | appC x => exact S.appC ok.inv x ih
      | tappC A => exact S.tappC ok.inv A ih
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
end Languages.SystemF
