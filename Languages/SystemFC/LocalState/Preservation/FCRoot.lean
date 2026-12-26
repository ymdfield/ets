import Languages.SystemFC.LocalState.Preservation.LiftPlain

/-! FC root rules. Only type β changes dynamic declarations. Moving casts reuses the value's
evaluation path, replacing only outer frames. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n : Nat} {Γ : Env ops n 0 0}
  {w : World ops} {x y : Tm ops n 0 0} {A T : Ty ops n} {q : Co ops n 0}

theorem putCast (a : EvalStack g w Γ x) (p : plain w n q) : EvalStack g w Γ (castTm x q) := by
  refine Stack.wrap (plugFrame := act g) (.inl (.embed (.inl (.sCastCong _ _ _ Γ q)))) ?_ a
  exact fun _ h => plainCast.mpr ⟨h,p⟩

theorem putApp (a : EvalStack g w Γ x) (p : plain w n y) : EvalStack g w Γ (app x y) := by
  refine Stack.wrap (plugFrame := act g) (.inl (.embed (.inl (.sAppCong _ _ _ Γ y)))) ?_ a
  exact fun _ h => plainApp.mpr ⟨h,p⟩

theorem putTapp (a : EvalStack g w Γ x) (p : plain w n A) : EvalStack g w Γ (tapp x A) := by
  refine Stack.wrap (plugFrame := act g) (.inl (.embed (.inl (.sTAppCong _ _ _ Γ A)))) ?_ a
  exact fun _ h => plainTapp.mpr ⟨h,p⟩

theorem putCapp (a : EvalStack g w Γ x) (p : plain w n q) : EvalStack g w Γ (capp x q) := by
  refine Stack.wrap (plugFrame := act g) (.inl (.embed (.inl (.sCAppCong _ _ _ Γ q)))) ?_ a
  exact fun _ h => plainCapp.mpr ⟨h,p⟩

theorem putCases {z} {ks : Alternatives z} {b c d : Fin z → Nat}
    {rhs : ∀ i, Tm ops (n+b i) (0+c i) (0+d i)}
    (a : EvalStack g w Γ x) (p : plain w n A) (r : ∀ i, plain w n (rhs i)) :
    EvalStack g w Γ (cases ks b c d A x rhs) := by
  refine Stack.wrap (plugFrame := act g) (.inl (.embed (.inl
    (.sCaseCong _ ks b c d _ _ _ Γ A rhs)))) ?_ a
  rintro _ h ((_ | _)|i)
  · exact plain_scope.mpr h
  · exact plain_scope.mpr p
  · exact plain_scope.mpr (r i)

private def applied (w : World ops) (A : Ty ops n) {γ} :
    (SystemFC.ops ⊕ₛ ops).Term .tm γ → World ops
  | .node (.inr (.inl (.tabs _))) _ => World.specialize w A
  | _ => w

private theorem afterTapp : World.afterEval w Γ (tapp x A) = applied w A x := by
  have same {γ δ : V.Scope .tm} (x : (SystemFC.ops ⊕ₛ ops).Term .tm γ) (e : γ = δ) :
      applied w A (inScope x e) = applied w A x := by cases e; rfl
  unfold World.afterEval tapp
  simp only [Signature.node]
  let δ := ((SystemFC.ops ⊕ₛ ops).container.next
    (i := ⟨.tm,scope n 0 0⟩) (.inr (.inl .tapp)) true).2
  have eq : scope n 0 0 (s := .tm) = δ := by funext v h; cases v <;> first | rfl | contradiction
  rw [← same x eq]
  cases e : inScope x eq with
  | node a f =>
    try erw [e]
    rcases a with v|a|a <;> try rfl
    cases a <;> try rfl
    exact congrArg (World.specialize w) Base.scopeRoundTrip

private theorem iotaPlain {b c d} {ts : Fin b → Ty ops n} {gs : Fin c → Co ops n 0}
    {xs : Fin d → Tm ops n 0 0} {e : Tm ops (n+b) (0+c) (0+d)}
    (t : ∀ i, plain w n (ts i)) (q : ∀ i, plain w n (gs i)) (x : ∀ i, plain w n (xs i))
    (u : plain w n e) :
    plain w n (subst (joinVec tvar ts) (joinVec cvar gs) (joinVec var xs) e) := by
  refine plainSubst u (fun _ => id) (Nat.le_add_right ..) (Nat.le_refl _)
    (LookupMap.fixed (Nat.le_refl _) ?_) ?_ ?_ ?_
  · intro i
    cases i using Fin.addCases with
    | left i => intro h; rw [joinVec,Fin.addCases_left]; rfl
    | right i => simp; omega
  · intro i
    cases i using Fin.addCases with
    | left i => rw [joinVec,Fin.addCases_left]; intro j; cases j
    | right i => rw [joinVec,Fin.addCases_right]; exact t i
  all_goals
    intro i
    cases i using Fin.addCases with
    | left i => nomatch i
    | right i => rw [joinVec,Fin.addCases_right]; first | exact q i | exact x i

private theorem plainNth {i h} (a : plain w n q) : plain w n (nth i q h) :=
  fun _ => plain_scope.mpr a

theorem fcEvalRoot (wf : PreservationReq g)
    (step : SystemFC.Root (globals g) (Holds g)
      (fun i t => Derives finals ⟨.inl i,t⟩) (.eval n 0 0 Γ) x y)
    (ty : Holds g (.has Γ x T)) (stack : EvalStack g w Γ x) :
    EvalResult g Γ w (World.afterEval w Γ x) y T := by
  cases step
  case sBeta =>
    obtain ⟨a,p⟩ := ordinaryApp stack (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    obtain ⟨u,b⟩ := evalLam a
    have t := plain_scope.mp (b false)
    refine ⟨.same,.focus ?_ u,betaPreserves ty t p⟩
    refine plainSubst t (fun _ => id) (Nat.le_refl _) (Nat.le_refl _)
      (LookupMap.fixed (Nat.le_refl _) (fun _ _ => rfl)) ?_ (fun i => nomatch i) ?_
    · intro i j; cases j
    · intro i; cases i using Fin.lastCases with
      | last => rw [snoc_last]; exact p
      | cast i => nomatch i
  case sTBeta =>
    rename_i v
    rw [afterTapp]
    obtain ⟨t,p⟩ := evalTapp stack
    have z := valuePath v (evalTabs t)
    obtain ⟨d,b⟩ := z.body
    refine ⟨.keep (fun l => specialOuter l),?_,tBetaPreserves ty b⟩
    obtain ⟨_,_,_,f,a⟩ := Base.tappInv ty
    obtain ⟨_,eq,_⟩ := Base.tabsInv f
    cases (Base.allInj eq).1
    rw [← removeLast]
    exact z.specialize .here a p
  case sCBeta =>
    obtain ⟨a,p⟩ := evalCapp stack
    obtain ⟨u,b⟩ := evalCabs a
    have t := plain_scope.mp (b (.inr ()))
    refine ⟨.same,.focus ?_ u,cBetaPreserves ty t⟩
    refine plainSubst t (fun _ => id) (Nat.le_refl _) (Nat.le_refl _)
      (LookupMap.fixed (Nat.le_refl _) (fun _ _ => rfl)) ?_ ?_ (fun i => nomatch i)
    · intro i j; cases j
    · intro i; cases i using Fin.lastCases with
      | last => rw [snoc_last]; exact p
      | cast i => nomatch i
  case sIota =>
    obtain ⟨a,_,b⟩ := evalCases stack
    obtain ⟨u,p⟩ := conStack.1 a
    obtain ⟨t,q,x⟩ := (conStack (g := g) (Γ := Γ)).2.mp p
    refine ⟨.same,.focus (iotaPlain ?_ q x (b _)) u,iotaPreserves ty (b _) x⟩
    intro j
    have h := t (j.natAdd _)
    rw [joinVec,Fin.addCases_right] at h; exact h
  case sTrans =>
    obtain ⟨t,p⟩ := evalCast stack
    obtain ⟨a,q⟩ := evalCast t
    exact ⟨.same,putCast a (plainTrans q p),Base.transPreserves ty⟩
  case sPush =>
    rename_i cond
    obtain ⟨a,p⟩ := ordinaryApp stack (by intro e; cases e) (by intro e; cases e) (by intro e; cases e)
    obtain ⟨b,q⟩ := evalCast a
    exact ⟨.same,putCast (putApp b (plainCast.mpr ⟨p,fun _ => plain_scope.mpr (plainNth q)⟩))
      (plainNth q),Base.pushPreserves cond.2 ty⟩
  case sTPush =>
    rw [afterTapp]
    rename_i cond
    obtain ⟨a,p⟩ := evalTapp stack
    obtain ⟨b,q⟩ := evalCast a
    refine ⟨.same,putCast (putTapp b p) ?_,Base.tPushPreserves cond.2.1 cond.2.2 ty⟩
    rintro (_|_); exact plain_scope.mpr p; exact plain_scope.mpr q
  case sCPush =>
    rename_i cond
    obtain ⟨a,p⟩ := evalCapp stack
    obtain ⟨b,q⟩ := evalCast a
    exact ⟨.same,putCast (putCapp b (plainTrans (plainTrans (plainNth (plainNth q)) p)
      (fun _ => plain_scope.mpr (plainNth (plainNth q))))) (plainNth q),
      Base.cPushPreserves (wellFormed.mp wf) cond.2.1 cond.2.2 ty⟩
  case sAPush =>
    obtain ⟨a,p⟩ := evalCast (evalTabs stack)
    refine ⟨.same,putCast (.underTabs a) ?_,Base.aPushPreserves (wellFormed.mp wf) ty⟩
    intro i; cases i; apply plain_scope.mpr
    exact staticPlain (fun h => h) (fun _ => id) p
  case sKPush =>
    rename_i cond
    obtain ⟨a,t,b⟩ := evalCases stack
    obtain ⟨c,q⟩ := evalCast a
    obtain ⟨u,p⟩ := conStack.1 c
    exact ⟨.same,putCases (.focus (plainPush cond.1 cond.2 q p) u) t b,
      Base.kPushPreserves (wellFormed.mp wf) cond.1 cond.2 ty⟩

end Languages.SystemFC.WithST
