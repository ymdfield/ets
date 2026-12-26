import Languages.SystemFC.LocalState.Stack.ExecStack

/-! The leading sequence of type abstractions determines location matching depth in ordinary
evaluation values. Evaluation skips constructor arguments. `seq` closes the sequence; type
application carries its argument beneath it. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n a c d : Nat} {Γ : Env ops n 0 0}
  {w : World ops} {x : Tm ops n 0 0}

private theorem foldStack {α : Type} (f : Tm ops n 0 0 → α → Tm ops n 0 0) (P : α → Prop)
    (head : ∀ t b, primHead (f t b) = primHead t)
    (inv : ∀ {t b}, primHead t = none → EvalStack g w Γ (f t b) → EvalStack g w Γ t ∧ P b)
    (plainF : ∀ {t b}, plain w n (f t b) ↔ plain w n t ∧ P b)
    (bs : List α) (hx : primHead x = none) :
    primHead (bs.foldl f x) = none ∧
    (EvalStack g w Γ (bs.foldl f x) → EvalStack g w Γ x ∧ ∀ b ∈ bs, P b) ∧
    (plain w n (bs.foldl f x) ↔ plain w n x ∧ ∀ b ∈ bs, P b) := by
  induction bs generalizing x with
  | nil => simp [hx]
  | cons b bs ih =>
    obtain ⟨h,i,p⟩ := ih ((head x b).trans hx)
    refine ⟨h,?_,?_⟩
    · intro s
      obtain ⟨u,v⟩ := i s
      obtain ⟨t,q⟩ := inv hx u
      exact ⟨t,List.forall_mem_cons.mpr ⟨q,v⟩⟩
    · simp only [List.foldl_cons,p,plainF,List.forall_mem_cons,and_assoc]

theorem conStack {i} {ts : Fin a → Ty ops n} {gs : Fin c → Co ops n 0}
    {xs : Fin d → Tm ops n 0 0} :
    (EvalStack g w Γ (con i ts gs xs) → Scoped g w Γ ∧ plain w n (con i ts gs xs)) ∧
    (plain w n (con i ts gs xs) ↔
      (∀ j, plain w n (ts j)) ∧ (∀ j, plain w n (gs j)) ∧ ∀ j, plain w n (xs j)) := by
  obtain ⟨ht,it,pt⟩ := foldStack (g := g) (Γ := Γ) (w := w) tapp (plain w n)
    headTapp (fun _ => evalTapp) plainTapp (List.ofFn ts) (x := dataCon i) rfl
  obtain ⟨hc,ic,pc⟩ := foldStack (g := g) (Γ := Γ) (w := w) capp (plain w n)
    headCapp (fun _ => evalCapp) plainCapp (List.ofFn gs) ht
  obtain ⟨_,ix,px⟩ := foldStack (g := g) (Γ := Γ) (w := w) app (plain w n) headApp
    (fun e h => ordinaryApp h (by simp [e]) (by simp [e]) (by simp [e])) plainApp (List.ofFn xs) hc
  have base : plain w n (dataCon (E := ops) (n := n) (u := 0) (m := 0) i) := fun j => nomatch j
  constructor
  · intro s
    obtain ⟨u,v⟩ := ix s
    obtain ⟨k,b⟩ := ic u
    obtain ⟨z,t⟩ := it k
    exact ⟨evalData z,px.mpr ⟨pc.mpr ⟨pt.mpr ⟨base,t⟩,b⟩,v⟩⟩
  · simp [con,px,pc,pt,base,and_assoc,List.mem_ofFn]

inductive Leading (g : WithPrelude source) (w : World ops) :
    ∀ {n}, Env ops n 0 0 → Tm ops n 0 0 → Prop where
  | here {n : Nat} {Γ : Env ops n 0 0} {x : Tm ops n 0 0} :
      Scoped g w Γ ∧ plain w n x → Leading g w Γ x
  | tabs {n : Nat} {Γ : Env ops n 0 0} {k : Kind} {x : Tm ops (n+1) 0 0} :
      Leading g w (Γ.ty k) x → Leading g w Γ (SystemFC.tabs k x)

theorem Leading.seal (v : Leading g w Γ x) : Scoped g (World.seal w n) Γ := by
  induction v with
  | here h => exact h.1.sealHere
  | @tabs n _ _ _ _ ih =>
    have h := ih.sealTy
    rw [sealTwice w (Nat.le_succ n)] at h
    exact h

theorem Leading.body (v : Leading g w Γ x) : ∃ d, plain w d x := by
  induction v with
  | here h => exact ⟨_,h.2⟩
  | tabs _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d,fun _ => plain_scope.mpr h⟩

private def ValuePath (g : WithPrelude source) (w : World ops) (j : Sigma (ST.Config ops)) : Prop :=
  ∀ {n} {Γ : Env ops n 0 0} {x : Tm ops n 0 0}, j = ⟨val n 0 0 Γ,x⟩ →
    EvalStack g w Γ x → Leading g w Γ x

private theorem pathCases : IC.Cases finals finals (ValuePath g w) := by
  rintro j (⟨i,⟨(⟨a,p⟩ | e),rfl⟩⟩ | ⟨a,p⟩ | e) ps ih
  · cases a <;> obtain ⟨rfl⟩ := p <;> intro n Γ x e <;> cases e <;> intro s
    case vLam.refl => exact .here (evalLam s)
    case vCo.refl => exact .here (evalCabs s)
    case vCon.refl => exact .here (conStack.1 s)
    case vAll.refl => exact .tabs (ih (0 : Fin 1) rfl (evalTabs s))
  · cases e
  · cases a <;> obtain ⟨rfl⟩ := p <;> intro n Γ x e <;> cases e <;> intro h <;> apply Leading.here
    case primV.refl => exact ⟨evalOp h,fun i => nomatch i⟩
    case oneTy.refl =>
      obtain ⟨a,b⟩ := evalTapp h
      exact ⟨evalOp a,plainTapp.mpr ⟨(fun i => nomatch i),b⟩⟩
    case twoTy.refl => exact evalOp2 h
    case bindTy.refl =>
      obtain ⟨a,b⟩ := evalTapp h
      obtain ⟨u,v⟩ := evalOp2 a
      exact ⟨u,plainTapp.mpr ⟨v,b⟩⟩
    case partialBind.refl =>
      obtain ⟨a,b⟩ := ordinaryApp h (by simp [headTapp,headOp]) (by simp [headTapp,headOp])
        (by simp [headTapp,headOp])
      obtain ⟨c,d⟩ := evalTapp a
      obtain ⟨u,v⟩ := evalOp2 c
      exact ⟨u,plainApp.mpr ⟨plainTapp.mpr ⟨v,d⟩,b⟩⟩
    case partialRef.refl =>
      rename_i cond _
      rcases cond with rfl|rfl|rfl|rfl <;> exact evalPartial (by intro e; cases e) h
    case pureV.refl | newV.refl => exact evalPartial (by intro e; cases e) h
    case bindV.refl => exact evalBind h
    case getV.refl => exact evalGet h
    case setV.refl => exact evalSet h
    case locV.refl => exact evalLoc h
  · cases e

theorem valuePath (v : Derives finals ⟨val n 0 0 Γ,x⟩) (s : EvalStack g w Γ x) :
    Leading g w Γ x := (pathCases (g := g) (w := w)).derive v rfl s

theorem finalSeal (v : Derives finals ⟨eval n 0 0 Γ,x⟩) (s : EvalStack g w Γ x) :
    Scoped g (World.seal w n) Γ := by
  rcases v with ⟨(⟨i,⟨(⟨a,p⟩ | e),eq⟩⟩ | ⟨a,p⟩ | e),ps⟩
  · cases a <;> obtain ⟨rfl⟩ := p <;> cases eq
    case done.refl => exact (valuePath (ps (0 : Fin 1)) s).seal
    case castDone.refl => exact (valuePath (ps (0 : Fin 1)) (evalCast s).1).seal
  · cases e
  · cases a <;> obtain ⟨eq⟩ := p <;> cases eq
  · cases e

theorem Leading.specialize {m k} {Δ : Env ops (k+1) 0 0} {Θ : Env ops k 0 0}
    {t : Tm ops (k+1) 0 0} {Γ : Env ops m 0 0} {K A}
    (v : Leading g w Δ t) (a : Inserted Γ K Δ Θ) (arg : Holds g (.kind Γ A K))
    (p : plain w m A) :
    EvalStack g (World.specialize w A) Θ (subst (removeTy A a.le) cvar var t) := by
  suffices aux : ∀ {l} {D : Env ops l 0 0} {e : Tm ops l 0 0}, Leading g w D e →
      ∀ {k} {Θ : Env ops k 0 0} (eq : l = k+1) (a : Inserted Γ K (eq ▸ D) Θ),
      EvalStack g (World.specialize w A) Θ (subst (removeTy A a.le) cvar var (eq ▸ e)) from
    aux v rfl a
  clear a v Δ t Θ k
  intro l D e z
  induction z with
  | here h =>
    rintro k Θ rfl a
    exact .focus (plainSubst h.2 (specialIssued A) (Nat.le_refl _) (Nat.le_refl _)
      (specialMap A a.le) (removePlain a.le p) (fun i => nomatch i) (fun i => nomatch i))
      (h.1.specialize a arg p)
  | tabs v ih =>
    rintro k Θ rfl a
    rw [Base.substTabs,removeUnder]
    have b := ih (Θ := Θ.ty _) rfl (.under _ a)
    apply Stack.underTabs
    rw [show Base.upCo (cvar (E := ops) (n := k) (u := 0)) 1 0 = cvar by funext i; exact Fin.elim0 i,
      show Base.upTm (var (E := ops) (n := k) (u := 0) (m := 0)) 1 0 0 = var by funext i; exact Fin.elim0 i]
    exact b

end Languages.SystemFC.WithST
