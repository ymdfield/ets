import Languages.SystemFC.LocalState.Preservation.Frames

/-! Preservation theorem of paper proof §6. Vary the induction conclusion by mode encountered from
the initial judgment. When advancing to the right comparison operand, use matching of the left
operand to determine stack orientation. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
open Base (appHas appInv)
variable {g : WithPrelude source} {w v : World ops}

private theorem stFrame (wf : PreservationReq g) {i j} (f : ST.Frame ops (Holds g) i j)
    (x y : ST.Config ops i) (step : Active i x)
    (ih : Pres g w v i x y) : Pres g w v j (ST.fill f x) (ST.fill f y) := by
  rcases f with ⟨n,u,m,r,Γ⟩ | ⟨n,u,m,r,Γ,h⟩ | ⟨n,u,m,r,Γ,_,_,_,k,state⟩ | ⟨n,u,m,r,Γ,q⟩ |
    @⟨n,u,m,Γ,s,A⟩ | @⟨n,u,m,Γ,s,A,t⟩ | @⟨n,u,m,Γ,r,h,s,A,state⟩ |
    @⟨n,u,m,Γ,r,h,s,A,t,state⟩ | @⟨n,u,m,Γ,s,A,t⟩ | @⟨n,u,m,Γ,s,A,t,matchT⟩ | @⟨n,u,m,Γ,t⟩
  all_goals cases u <;> cases m <;> try trivial
  case underRun.zero.zero => exact runFrame (z := x) (z' := y) ih
  case ordinary.zero.zero => exact EvalPres.ordinary (h := h) ih wf step
  case underBind.zero.zero => exact bindFrame (z := x) (z' := y) wf ih k state
  case underCast.zero.zero => exact ExecPres.cast (z := x) (z' := y) ih q
  case forceGet.zero.zero =>
    intro T heap ty stack
    obtain ⟨rfl,b⟩ := getInv ty
    obtain ⟨wait,a,p,q⟩ := execGet stack
    obtain ⟨c,e,k⟩ := ih.1 b a
    obtain ⟨ks,ka⟩ := kindSTInv (termRegular wf ty)
    have u := c.waiting wf heap wait
    refine ⟨c,?_,heap,sameStores,getHas k⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.forceGet Γ r h s A state))) ?_ e
    exact fun _ z => ⟨u.1,u.2,plainGet.mpr ⟨c.ty ks p,c.ty ka q,z⟩⟩
  case forceSet.zero.zero =>
    intro T heap ty stack
    obtain ⟨rfl,b,l⟩ := setInv ty
    obtain ⟨wait,a,p,q,d⟩ := execSet stack
    obtain ⟨c,e,k⟩ := ih.1 b a
    obtain ⟨ks,ka⟩ := kindSTInv (termRegular wf (getHas b))
    have u := c.waiting wf heap wait
    refine ⟨c,?_,heap,sameStores,setHas k l⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.forceSet Γ r h s A t state))) ?_ e
    exact fun _ z => ⟨u.1,u.2,plainSet.mpr ⟨c.ty ks p,c.ty ka q,z,c.term wf l d⟩⟩
  all_goals
    refine ⟨?_,by intro _ _ _ _ _ _ e; cases e⟩
    intro T ty stack
  case matchRead.zero.zero =>
    obtain ⟨_,op,b⟩ := appInv ty
    obtain ⟨p,a⟩ := evalRead stack
    obtain ⟨c,e,k⟩ := ih.1 b a
    refine ⟨c,?_,appHas op k⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.matchRead Γ s A))) ?_ e
    exact fun _ z => plainApp.mpr ⟨c.term wf op p,z⟩
  case matchWrite.zero.zero =>
    obtain ⟨_,f,l⟩ := appInv ty
    obtain ⟨_,op,b⟩ := appInv f
    obtain ⟨p,a,q⟩ := evalWrite stack
    obtain ⟨c,e,k⟩ := ih.1 b a
    refine ⟨c,?_,appHas (appHas op k) l⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.matchWrite Γ s A t))) ?_ e
    exact fun _ z => plainApp.mpr ⟨plainApp.mpr ⟨c.term wf op p,z⟩,c.term wf l q⟩
  case eqLeft.zero.zero =>
    obtain ⟨_,f,l⟩ := appInv ty
    obtain ⟨_,op,b⟩ := appInv f
    obtain ⟨p,h⟩ := evalEq stack
    rcases h with ⟨a,q⟩|⟨⟨_,_,_,m⟩,_⟩
    · obtain ⟨c,e,k⟩ := ih.1 b a
      refine ⟨c,?_,appHas (appHas op k) l⟩
      refine Stack.wrap (plugFrame := act g) (.inr (.inl (.eqLeft Γ s A t))) ?_ e
      exact fun _ z => plainApp.mpr ⟨plainApp.mpr ⟨c.term wf op p,z⟩,c.term wf l q⟩
    · exact False.elim (noMatchActive step m)
  case eqRight.zero.zero =>
    obtain ⟨_,f,b⟩ := appInv ty
    obtain ⟨p,h⟩ := evalEq stack
    have a : plain w n t ∧ EvalStack g w Γ x := by
      rcases h with ⟨a,q⟩|⟨_,u⟩
      · obtain ⟨_,_,_,m⟩ := matchT
        obtain ⟨d,l⟩ := evalMatch m a
        exact ⟨l,.focus q d⟩
      · exact u
    obtain ⟨c,e,k⟩ := ih.1 b a.2
    refine ⟨c,?_,appHas f k⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.eqRight Γ s A t matchT))) ?_ e
    exact fun _ z => plainApp.mpr ⟨c.term wf f (plainApp.mpr ⟨p,a.1⟩),z⟩
  case seqFirst.zero.zero =>
    obtain ⟨⟨_,b⟩,l⟩ := seqInv ty
    obtain ⟨a,p⟩ := evalSeq stack
    obtain ⟨c,e,k⟩ := ih.1 b a
    refine ⟨c,?_,seqHas k l⟩
    refine Stack.wrap (plugFrame := act g) (.inr (.inl (.seqFirst Γ t))) ?_ e
    exact fun _ z => plainSeq.mpr ⟨z,c.term wf l p⟩

private theorem presFrame (wf : PreservationReq g) {i j} (f : Frames g i j)
    {x y : ST.Config ops i} (h : Active i x ∧ Pres g w v i x y) :
    Active j (act g f x) ∧ Pres g w v j (act g f x) (act g f y) := by
  refine ⟨frameActive f h.1,?_⟩
  rcases f with ⟨f|e⟩ | f | e
  · exact fcFrame wf f _ _ h.1 h.2
  · cases e
  · exact stFrame wf f _ _ h.1 h.2
  · cases e

/-- A local change need only preserve the active judgment. Lifting it through the context
also covers heap replacement, which is not a reduction rule. -/
theorem preserveContext (wf : PreservationReq g) {i j} (E : Ctx (Frames g) i j)
    {a b : (WithST g).dyn.Config i} (p : Active i a.2 ∧ Pres g a.1 b.1 i a.2 b.2) :
    Active j (enclose E a).2 ∧
      Pres g (enclose E a).1 (enclose E b).1 j (enclose E a).2 (enclose E b).2 := by
  induction E with
  | hole => exact p
  | wrap f _ ih => exact presFrame wf f ih

theorem preservationAtStart (wf : PreservationReq g) : PreservationAt (WithST g) (WithST g).start := by
  intro a b T ok step
  obtain ⟨_,E,x,y,r,rfl,rfl⟩ := (WithST g).dyn.step_iff.mp step
  obtain ⟨stack,t⟩ := ok_iff.mp ok
  exact ok_iff.mpr ((preserveContext wf E (a := x) (b := y) ⟨rootActive r,presRoot wf r⟩).2 t stack)

end Languages.SystemFC.WithST
