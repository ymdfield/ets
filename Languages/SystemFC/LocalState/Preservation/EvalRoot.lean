import Languages.SystemFC.LocalState.Preservation.Change

/-! ST roots in ordinary evaluation. At region exit transport matches for locations in the return
value separately from outer declarations. Expanding an update adds only term variables. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n : Nat} {Γ : Env ops n 0 0} {w v : World ops}
  {x y : Tm ops n 0 0} {s A T : Ty ops n}

theorem plainLam {u m} {t : Tm ops n u (m+1)} (a : plain w n A) (b : plain w n t) :
    plain w n (lam A t) := by
  rintro (_|_); exact plain_scope.mpr b; exact plain_scope.mpr a

private theorem plainUnit : plain w n (unitTy (E := ops) (n := n)) := by
  intro i; cases i; apply plain_scope.mpr; intro j; cases j

private theorem plainWeaken (p : plain w n x) :
    plain w n (subst tvar cvar (fun i => var (m := 0+1) i.castSucc) x) := by
  refine plainSubst p (fun _ => id) (Nat.le_refl _) (Nat.le_refl _)
    (LookupMap.fixed (Nat.le_refl _) (fun _ _ => rfl)) ?_ (fun i => nomatch i) (fun i => nomatch i)
  intro i j; cases j

private theorem modifyResult {p} (which : p = Prim.modifySTRef ∨ p = Prim.modifySTRef')
    (ty : Holds g (.has Γ (app (app (op2 p s A) x) y) T))
    (stack : EvalStack g w Γ (app (app (op2 p s A) x) y))
    (before : Tm ops n 0 1 → Tm ops n 0 1 → Tm ops n 0 1)
    (seq : ∀ {u v}, Holds g (.has (.tm Γ A) u A) → Holds g (.has (.tm Γ A) v (st s unitTy)) →
       Holds g (.has (.tm Γ A) (before u v) (st s unitTy)))
    (safe : ∀ {u v}, plain w n u → plain w n v → plain w n (before u v)) :
    EvalResult g Γ w w (updateBody before s A x y) T := by
  have e : primHead (app (op2 p s A) x) = some p := (headApp ..).trans (headOp ..)
  obtain ⟨u,b⟩ := ordinaryApp stack (by rcases which with rfl|rfl <;> simp [e])
    (by rcases which with rfl|rfl <;> simp [e]) (by rcases which with rfl|rfl <;> simp [e])
  obtain ⟨a,q⟩ := evalPartial (by rcases which with rfl|rfl <;> intro h <;> cases h) u
  obtain ⟨k,c⟩ := plainApp.mp q
  obtain ⟨j,t⟩ := plainOp2.mp k
  have f := (plainApp (y := var (Fin.last 0))).mpr ⟨plainWeaken b,fun i => nomatch i⟩
  refine ⟨.same,.focus ?_ a,updateHas which ty c b before seq⟩
  exact plainApp.mpr ⟨plainApp.mpr ⟨plainTapp.mpr ⟨plainOp2.mpr ⟨j,t⟩,plainUnit⟩,
    plainApp.mpr ⟨plainOp2.mpr ⟨j,t⟩,c⟩⟩,plainLam t
      (safe f (plainApp.mpr ⟨plainApp.mpr ⟨plainOp2.mpr ⟨j,t⟩,plainWeaken c⟩,f⟩))⟩

private theorem afterRun (r) (z : State ops n 0 0) :
    World.afterEval w Γ (closeRun r z) = World.finish w r Γ.types z.1.2.1 := by
  unfold World.afterEval closeRun Runtime.run
  apply congrArg (World.finish w r Γ.types)
  funext i
  exact Base.scopeRoundTrip

theorem stEvalRoot (wf : PreservationReq g)
    (step : ST.Root (Holds g) (fun i t => Derives finals ⟨i,t⟩) (eval n 0 0 Γ) x y)
    (ty : Holds g (.has Γ x T)) (stack : EvalStack g w Γ x) :
    EvalResult g Γ w (World.afterEval w Γ x) y T := by
  cases step
  case exit =>
    rw [afterRun]
    obtain ⟨a,u,p⟩ := execPartial (by intro e; cases e) (evalRun stack)
    obtain ⟨heap,act⟩ := execInv (runInv ty).1
    have v := (retInv act).2.1
    have b := (plainApp.mp p).2
    exact ⟨.finish u.1 heap.1,.focus (finishReturn u.1 v b) (a.finish heap.2.1),
      exitPreserves _ wf ty b⟩
  case read =>
    rename_i m
    obtain ⟨_,_,_,m⟩ := m
    obtain ⟨k,u⟩ := evalRead stack
    obtain ⟨a,p⟩ := evalMatch m u
    obtain ⟨j,t⟩ := plainOp2.mp k
    obtain ⟨rfl,h⟩ := readInv ty
    exact ⟨.same,.focus (plainGet.mpr ⟨j,t,p⟩) a,getHas h⟩
  case write =>
    rename_i m
    obtain ⟨_,_,_,m⟩ := m
    obtain ⟨k,u,b⟩ := evalWrite stack
    obtain ⟨a,p⟩ := evalMatch m u
    obtain ⟨j,t⟩ := plainOp2.mp k
    have ref := (plainBin (h := refHead)).mpr ⟨j,t⟩
    refine ⟨.same,.focus ?_ a,writePreserves ty⟩
    exact plainApp.mpr ⟨plainApp.mpr ⟨plainTapp.mpr ⟨plainOp2.mpr ⟨j,ref⟩,plainUnit⟩,
      plainSet.mpr ⟨j,t,p,b⟩⟩,plainLam ref (plainRet j plainUnit (fun i => nomatch i))⟩
  case modify => exact modifyResult (.inl rfl) ty stack _ (fun _ h => h) (fun _ h => h)
  case modify' => exact modifyResult (.inr rfl) ty stack _ seqHas (fun p q => plainSeq.mpr ⟨p,q⟩)
  case force =>
    rename_i done
    obtain ⟨t,p⟩ := evalSeq stack
    exact ⟨.keep (fun l => sealPlain l),.focus (sealPlain (Nat.le_refl _) p) (finalSeal done t),
      (seqInv ty).2⟩
  case compare =>
    rename_i mx my
    obtain ⟨rfl,t,_⟩ := compareInv ty
    obtain ⟨_,h⟩ := evalEq stack
    have a : Scoped g w Γ := by
      rcases h with ⟨u,_⟩ | ⟨_,_,u⟩
      · exact (evalMatch mx u).1
      · exact (evalMatch my u).1
    exact ⟨.same,.focus (fun i => nomatch i) a,boolHas (validOfHas t) _⟩

theorem enterResult (step : ST.Allocation (Holds g) (eval n 0 0 Γ) (w,x) (v,y))
    (ty : Holds g (.has Γ x T)) (stack : EvalStack g w Γ x) : EvalResult g Γ w v y T := by
  cases step
  rename_i fresh
  obtain ⟨u,p⟩ := ordinaryApp stack (by rw [headTapp]; intro e; cases e)
    (by rw [headTapp]; intro e; cases e) (by rw [headTapp]; intro e; cases e)
  have a := evalOp (evalTapp u).1
  have live : (w ++ [.live])[w.length]? = some (.live : RegionDecl ops) := by simp
  exact ⟨.keep (fun _ => enterPlain),.underRun (.focus
    ⟨live,(fun i => nomatch i),plainTapp.mpr ⟨enterPlain p,live⟩⟩ a.enter),
    enterPreserves fresh ty p⟩

end Languages.SystemFC.WithST
