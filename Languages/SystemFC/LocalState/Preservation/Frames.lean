import Languages.SystemFC.LocalState.Preservation.Ordinary

/-! Restrict world-change guarantees to the outer type variable count at type abstractions and to
outer declarations at active regions. After allocation transport the continuation to the new
store. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (appHas tappHas cappHas)
variable {g : WithPrelude source} {n r : Nat} {Γ : Env ops n 0 0}
  {w v : World ops} {x y : Tm ops n 0 0} {z z' : State ops n 0 0}

theorem fcFrame (wf : PreservationReq g) {i j} (f : SystemFC.Frame ops i j)
    (x y : SystemFC.Config ops i)
    (step : Active (.inl i) x)
    (ih : Pres g w v (.inl i) x y) :
    Pres g w v (.inl j) (SystemFC.fill f x) (SystemFC.fill f y) := by
  rcases f with _ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ | ⟨_,u,m,_,_⟩ |
    ⟨_,u,m,_,q⟩ | ⟨z,ks,b,c,d,n,u,m,Γ,A,rhs⟩
  case observe =>
    intro T ty stack
    obtain ⟨_,a,t⟩ := ih.1 ty (evalTop stack)
    exact ⟨Stack.wrap (plugFrame := act g) (.inl (.embed (.inl .observe))) (fun _ => id) a,t⟩
  all_goals cases u <;> cases m <;> try trivial
  case sCastCong.zero.zero => exact castFrame wf step ih q
  all_goals
    refine ⟨?_,by intro _ _ _ _ _ _ e; cases e⟩
    intro T ty stack
  case sTAbsCong.zero.zero =>
    obtain ⟨_,rfl,t⟩ := Base.tabsInv ty
    obtain ⟨c,a,k⟩ := ih.1 t (evalTabs stack)
    exact ⟨c.outer (Nat.le_succ _) (fun _ => unusedTy.mp),.underTabs a,Base.tabsHas k⟩
  case sAppCong.zero.zero =>
    obtain ⟨_,t,b⟩ := Base.appInv ty
    obtain ⟨s,p⟩ := movingApp step stack
    obtain ⟨c,a,k⟩ := ih.1 t s
    exact ⟨c,putApp a (c.term wf b p),appHas k b⟩
  case sTAppCong.zero.zero =>
    obtain ⟨_,_,rfl,t,b⟩ := Base.tappInv ty
    obtain ⟨s,p⟩ := evalTapp stack
    obtain ⟨c,a,k⟩ := ih.1 t s
    exact ⟨c,putTapp a (c.ty b p),tappHas k b⟩
  case sCAppCong.zero.zero =>
    obtain ⟨_,_,_,_,t,b⟩ := Base.cappInv ty
    obtain ⟨s,p⟩ := evalCapp stack
    obtain ⟨c,a,k⟩ := ih.1 t s
    exact ⟨c,putCapp a (c.co b p),cappHas k b⟩
  case sCaseCong.zero.zero =>
    obtain ⟨eq,hA,p,a,ts,ds,ex,he,hs⟩ := Base.casesInv ty
    subst T
    obtain ⟨s,u,f⟩ := evalCases stack
    obtain ⟨ch,t,k⟩ := ih.1 he s
    refine ⟨ch,putCases t (ch.ty hA u) (fun i => ch.branch wf (hs i).2.2 (f i)),?_⟩
    refine Base.CoreRules.apply ⟨.tmCase n 0 0 z p Γ ks b c d ds ts rhs A y a
      ⟨ex,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩,⟨rfl⟩⟩ ?_
    rintro (i | i)
    · exact Fin.cases k (Fin.cases hA (fun j => nomatch j)) i
    · exact (hs i).2.2

theorem bindFrame (wf : PreservationReq g) (a : ExecPres g Γ r w v z z')
    {s A B} (f : Tm ops n 0 0) (state : sameState (Holds g) Γ r s) :
    ExecPres g Γ r w v (z.1,bindM s A B z.2 f) (z'.1,bindM s A B z'.2 f) := by
  intro T heap ty stack
  obtain ⟨rfl,t,b,k,i,j⟩ := bindInv ty
  obtain ⟨u,p,q⟩ := execBind stack
  obtain ⟨c,h,m,inc,e⟩ := a heap t u
  have ok := m.2.1
  refine ⟨c,?_,m,inc,bindHas (kindCells k ok) (kindCells i ok) (kindCells j ok) e
    (termStores b q ok inc rfl)⟩
  obtain ⟨op,l⟩ := plainTapp.mp p
  obtain ⟨ps,pa⟩ := plainOp2.mp op
  refine Stack.wrap (plugFrame := act g) (.inr (.inl (.underBind _ _ _ r Γ s A B f state))) ?_ h
  exact fun _ d => ⟨d.1,d.2.1,plainApp.mpr ⟨plainApp.mpr ⟨plainTapp.mpr
    ⟨plainOp2.mpr ⟨c.ty k ps,c.ty i pa⟩,c.ty j l⟩,d.2.2⟩,c.term wf b q⟩⟩

theorem runFrame (a : ExecPres g Γ r w v z z') :
    EvalPres g Γ w v (closeRun r z) (closeRun r z') := by
  refine ⟨?_,by intro _ _ _ _ _ _ e; cases e⟩
  intro T ty stack
  obtain ⟨e,k⟩ := runInv ty
  obtain ⟨heap,t⟩ := execInv e
  obtain ⟨c,u,m,_,b⟩ := a heap t (evalRun stack)
  exact ⟨c.outer (Nat.le_refl _) Stores.add.includes,.underRun u,runHas m b k⟩

end Languages.SystemFC.WithST
