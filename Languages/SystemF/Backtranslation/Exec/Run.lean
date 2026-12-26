import Languages.SystemF.Backtranslation.Eval.Ordinary
import Languages.SystemF.Backtranslation.Exec.Phase

/-! At operation position `j` in the history, the back-translation has taken at least `j` steps
since the start. Combine the cases where the remaining `k` steps stay in this segment or
proceed to the next operation. For nested execution consume one `enter` step and use the
ordinary evaluation induction hypothesis. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {P : Family I 0} {r n j k : Nat} {H : Heap 0}
  {x : Expr} {h : History A P r n j H}

private def Prolonged (k : Nat) (P : Family I 0) (r n j : Nat) (H : Heap 0) (x : Expr) :=
  Far (.exec r) k (n,H,x) ∧ ∀ {a u}, P a u → Long (j+k) (WithFix.erase handler.val ◃ u)

private theorem prolong (h : History A P r n j H) (l : Far (.exec r) k (n,H,x))
    (more : ∀ {a W d}, h.ready a j W .any d → Long k d) : Prolonged k P r n j H x := by
  refine ⟨l,?_⟩
  intro a u v
  obtain ⟨_,_,_,_,b,_,_,cost⟩ := h.main v
  apply cost.far
  unfold runWith
  iterate 5 apply Long.arg
  exact more b

private theorem resume (ev : Evaluates k) (known : Known A r)
    (safe : Safe (.exec r) (n,H,x)) (given : h.Handed x) :
    Event A P r n j H x ∨ Prolonged k P r n j H x := by
  cases k with
  | zero => exact .inr (prolong h trivial (fun _ => trivial))
  | succ k =>
    obtain ⟨fs,y,X,K,rfl,l,c,g⟩ := given
    rcases give_phase (exec_phase (Evaluates.prev ev)) known safe l c g with e | ⟨f,t⟩
    · exact .inl e
    refine .inr (prolong h f ?_)
    intro a W d b
    obtain ⟨_,_,_,_,_,_,u,v,_,_,_,s⟩ := g b
    exact (((t v u).arg _).arg _ |>.arg _).before s

private theorem intervals (ev : Evaluates k) (known : Known A r)
    (safe : Safe (.exec r) (n,H,x)) (part : Event A P r n j H x ∨ Prolonged k P r n j H x) :
    Finished A P r n H x ∨ Prolonged k P r n j H x := by
  induction k generalizing n j H x with
  | zero =>
    rcases part with (endRun | ⟨_,_,_,h',s,_⟩) | l
    · exact .inl endRun
    · refine .inr ⟨trivial,?_⟩
      intro a u b
      obtain ⟨_,_,_,_,_,_,_,c⟩ := h'.main b
      exact Far.weaken (c.far (l := 0) trivial)
    · exact .inr l
  | succ k ih =>
    rcases part with (endRun | ⟨_,_,_,h',s,g⟩) | l
    · exact .inl endRun
    · have prev : Evaluates k := Evaluates.prev ev
      rcases ih prev (safe.after s.steps) (resume prev known (safe.after s.steps) g) with
        ⟨_,_,_,_,le,t,u⟩ | ⟨f,b⟩
      · exact .inl ⟨_,_,_,_,le,s.steps.trans t,u⟩
      · refine .inr ⟨s.far f,?_⟩
        intro a u v; rw [show j+(k+1) = j+1+k by omega]; exact b v
    · exact .inr l

theorem run_phase (ev : Evaluates k) : Runs k := by
  intro I A n x P Q known safe p q
  obtain ⟨ok,rfl⟩ := p.unop
  rw [lift_zero]
  let H : Heap 0 := ⟨0,Fin.elim0⟩
  let h := History.empty A Q n
  let F : Demand.Frame (.exec n) .eval := .inr (.underRun n)
  have enter : WithST.dyn.Step .eval (n,op .runST ◃ x) (n+1,run n H x) :=
    .root (.inr (.enter n x))
  have inside : Safe (.exec n) (n+1,H,x) :=
    @Safe.inside (.exec n) .eval (n+1,H,x) F (safe.after (.cons enter .refl))
  obtain ⟨X,l,a⟩ := History.initial (r := n) q
  have part : Event A Q n (n+1) 1 H x ∨ Prolonged k Q n (n+1) 1 H x := by
    rcases exec_phase ev (h := h) (fs := []) (x := x) known inside l .nil a with e | ⟨b,t⟩
    · exact .inl e
    refine .inr (prolong h b ?_)
    intro i W d v
    obtain ⟨_,_,_,_,_,_,u,⟨_,g,rfl⟩,_,_,_,s⟩ := a v
    exact (((t g u).arg _).arg _ |>.arg _).before s
  rcases intervals ev known inside part with ⟨m,G,y,R,le,t,u,w⟩ | ⟨l,b⟩
  · refine Match.next ev known safe le ⟨_,enter,(t.under F).trans
      (.cons (.root (.inr (.exit m n G y))) .refl)⟩ u ?_
    rintro i _ ⟨_,z,rfl,v,rfl⟩
    exact w v
  · refine .inl ⟨⟨_,enter,l.under F⟩,?_⟩
    rintro i _ ⟨_,z,rfl,v,rfl⟩
    rw [Nat.add_comm]; exact b v

theorem evaluates (k : Nat) : Evaluates k := by
  induction k with
  | zero => exact fun _ _ _ => .inl ⟨trivial,fun _ => trivial⟩
  | succ _ ih => exact ordinary ih (run_phase ih)

end Languages.SystemF.WithST.NoStrict.Replay
