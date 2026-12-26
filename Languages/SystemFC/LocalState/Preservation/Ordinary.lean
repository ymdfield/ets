import Languages.SystemFC.LocalState.Preservation.Overlap

/-! Overlap of ordinary evaluation and execution judgments in paper proof §6. For a cast in
execution, handle the inner step in the execution judgment itself without assuming an ordinary
evaluation stack. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n r : Nat} {Γ Δ : Env ops n 0 0}
  {w v : World ops} {x y : Tm ops n 0 0} {q : Co ops n 0}
  {h : Heap ops n 0 0} {z z' : State ops n 0 0}

theorem putExecCast (a : ExecStack g w Γ r z) (p : plain w n q) :
    ExecStack g w Γ r (z.1,castTm z.2 q) := by
  refine Stack.wrap (plugFrame := act g) (.inr (.inl (.underCast _ _ _ r Γ q))) ?_ a
  exact fun _ b => ⟨b.1,b.2.1,plainCast.mpr ⟨b.2.2,p⟩⟩

theorem sameStores : Stores Γ Γ tvar :=
  fun {_ _ ts} mem => ⟨_,ts,mem,Nat.le_refl _,fun i => (Base.substId (ts i)).symm⟩

def ExecPres (g : WithPrelude source) (Γ : Env ops n 0 0) (r : Nat) (w v : World ops)
    (z z' : State ops n 0 0) :=
  ∀ {T}, HeapTyped g Γ r z.1 → Holds g (.has (extendStore Γ r z.1.2.1) z.2 T) →
    ExecStack g w Γ r z → ExecResult g Γ r w v z.1 z' T

def EvalPres (g : WithPrelude source) (Γ : Env ops n 0 0) (w v : World ops)
    (x y : Tm ops n 0 0) :=
  (∀ {T}, Holds g (.has Γ x T) → EvalStack g w Γ x → EvalResult g Γ w v y T) ∧
  ∀ {Δ : Env ops n 0 0} {r} {h : Heap ops n 0 0} {t q},
    Γ = extendStore Δ r h.2.1 → x = castTm t q → ExecPres g Δ r w v (h,x) (h,y)

theorem EvalPres.ordinary (a : EvalPres g (extendStore Γ r h.2.1) w v x y)
    (wf : PreservationReq g) (s : Active (eval n 0 0 (extendStore Γ r h.2.1)) x) :
    ExecPres g Γ r w v (h,x) (h,y) := by
  intro T heap ty stack
  have view : ExecView g w Γ r h x := execView stack
  cases view with
  | ordinary wait e =>
    obtain ⟨c,u,t⟩ := a.1 ty e
    exact ⟨c,toOrdinary (c.waiting wf heap wait) u,heap,sameStores,t⟩
  | cast => exact a.2 rfl rfl heap ty stack
  | bind => exact False.elim (noBindActive s)
  | get | set => exact False.elim (s True.intro)

theorem ExecPres.cast (a : ExecPres g Γ r w v z z') (q : Co ops n 0) :
    ExecPres g Γ r w v (z.1,castTm z.2 q) (z'.1,castTm z'.2 q) := by
  intro T heap ty stack
  obtain ⟨_,t,co⟩ := Base.castInv ty
  obtain ⟨b,p⟩ := execCast stack
  obtain ⟨c,u,m,inc,f⟩ := a heap t b
  exact ⟨c,putExecCast u (c.co co p),m,inc,Base.castHas f (coCells co m.2.1)⟩

theorem castFrame (wf : PreservationReq g) (s : Active (eval n 0 0 Γ) x)
    (a : EvalPres g Γ w v x y) (q : Co ops n 0) :
    EvalPres g Γ w v (castTm x q) (castTm y q) := by
  constructor
  · intro T ty stack
    obtain ⟨_,t,co⟩ := Base.castInv ty
    obtain ⟨b,p⟩ := evalCast stack
    obtain ⟨c,u,f⟩ := a.1 t b
    exact ⟨c,putCast u (c.co co p),Base.castHas f co⟩
  · intro Δ r h _ _ eq _
    subst Γ
    exact ExecPres.cast (z := (h,x)) (z' := (h,y)) (a.ordinary wf s) q

theorem fcPresRoot (wf : PreservationReq g)
    (step : SystemFC.Root (globals g) (Holds g)
      (fun i t => Derives finals ⟨.inl i,t⟩) (.eval n 0 0 Γ) x y) :
    EvalPres g Γ w (World.afterEval w Γ x) x y := by
  refine ⟨fun t a => fcEvalRoot wf step t a,?_⟩
  intro Δ r h _ _ eq e
  subst Γ
  cases step <;> try cases e
  intro T heap ty stack
  obtain ⟨a,p⟩ := execCast stack
  obtain ⟨b,q⟩ := execCast a
  exact ⟨.same,putExecCast b (plainTrans q p),heap,sameStores,Base.transPreserves ty⟩

private theorem stPresRoot (wf : PreservationReq g)
    (step : ST.Root (Holds g) (fun i t => Derives finals ⟨i,t⟩) (eval n 0 0 Γ) x y) :
    EvalPres g Γ w (World.afterEval w Γ x) x y := by
  refine ⟨fun t a => stEvalRoot wf step t a,?_⟩
  intro _ _ _ _ _ _ eq
  cases step <;> cases eq

def Pres (g : WithPrelude source) (w v : World ops) :
    ∀ i, ST.Config ops i → ST.Config ops i → Prop
  | .inl .top,x,y => ∀ {T}, Holds g (.has .empty x T) → Stacked g w (.inl .top) x →
      Stacked g v (.inl .top) y ∧ Holds g (.has .empty y T)
  | .inl (.eval _ 0 0 Γ),x,y => EvalPres g Γ w v x y
  | .inr (.exec _ 0 0 Γ r),z,z' => ExecPres g Γ r w v z z'
  | _,_,_ => True

theorem presRoot (wf : PreservationReq g) {i} {a b : ST.Config ops i}
    (s : (WithST g).dyn.root i (w,a) (v,b)) : Pres g w v i a b := by
  rcases s with ⟨e,s⟩|s
  · change v = World.afterRoot w i a at e
    subst v
    rcases s with ⟨s|e⟩|s|e
    · rename_i k _ _
      cases k with
      | top | val => cases s
      | eval n u m Γ =>
        cases u <;> cases m <;> try trivial
        exact fcPresRoot wf s
    · cases e
    · rcases i with (_|⟨_,u,m,_⟩|_) | ⟨_,u,m,_,_⟩
      · cases s
      · cases u <;> cases m <;> try trivial
        exact stPresRoot wf s
      · cases s
      · cases u <;> cases m <;> try trivial
        intro T heap ty stack
        obtain ⟨p,u⟩ := execRootStack s stack
        exact ⟨.same,u,execRoot wf s p heap ty⟩
    · cases e
  · rcases i with (_|⟨_,u,m,_⟩|_) | ⟨_,u,m,_,_⟩
    · cases s
    · cases u <;> cases m <;> try trivial
      refine ⟨fun t a => enterResult s t a,?_⟩
      intro _ _ _ _ _ _ eq
      cases s <;> cases eq
    · cases s
    · cases u <;> cases m <;> try trivial
      intro T heap ty stack
      obtain ⟨p,u,rfl⟩ := execAllocationStack s stack
      exact ⟨.same,u,execAllocation s p heap ty⟩

end Languages.SystemFC.WithST
