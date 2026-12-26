import Languages.SystemF.Backtranslation.Heap.Cells

/-! A reference carrying the allocation-time continuation and initial term. Keeping the unfolding
equation for the restart function lets us return to just after allocation with any fresh mark
without assuming the function's correctness. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app

variable {I : Type} {j i : Nat} {last : Nat → Nat} {K X : Family (Index I) 0}
  {ready held : I → Rep}

def saved (j : Nat) (X : Family (Index I) 0) (a : I) : At :=
  fun W f x => f.before j ∧ X (a,W,f) x

def give (j i : Nat) (last : Nat → Nat) (K X : Family (Index I) 0) (a : I) : At :=
  fun W f d => f.before j ∧ ∃ k x pos addr tab, K (a,W,f) k ∧ X (a,W,f) x ∧
    Numeral j pos ∧ Numeral i addr ∧ Table last tab ∧ Head d (k ◃ x ◃ pos ◃ addr ◃ tab)

def refTerm (pos addr x s mark put get : Expr) :=
  triple ◃ addr ◃ (reader ◃ pos ◃ addr ◃ x ◃ s ◃ mark ◃ put ◃ get)
    ◃ (writer ◃ addr ◃ s ◃ mark ◃ put)

def Restart (x k pos addr tab s : Expr) :=
  ∀ mark put get, Head (s ◃ mark ◃ put ◃ get)
    (k ◃ refTerm pos addr x s mark put get ◃ (inc ◃ pos) ◃ (inc ◃ addr)
      ◃ (replace ◃ tab ◃ addr ◃ pos))

/-- The continuation in `born` predates marking and excludes the reference itself. Thus the same
condition applies directly after unfolding the restart function once. -/
def born (j i : Nat) (last : Nat → Nat) (K X : Family (Index I) 0) : Copies I :=
  fun a W u y => ∃ pos addr x k tab s mark put get,
    Numeral j pos ∧ Numeral i addr ∧ Table last tab ∧ Restart x k pos addr tab s ∧
    (∀ V : Marks, W <+: V → X (a,V,.any) x ∧
      ∀ v, K (a,V,.keep j [] v) k) ∧
    Numeral u mark ∧ Mark W u put get ∧ y = refTerm pos addr x s mark put get

def newRef (j i : Nat) (last : Nat → Nat) (K X : Family (Index I) 0) :=
  marked (born j i last K X) j []

def allocated (j i : Nat) (last : Nat → Nat) (K X : Family (Index I) 0) :=
  give (j+1) (i+1) (record last i j) K (newRef j i last K X)

private theorem restart_give {x k pos addr tab s mark put get W u f} {a : I}
    (np : Numeral j pos) (na : Numeral i addr) (t : Table last tab)
    (st : Restart x k pos addr tab s)
    (prev : ∀ V : Marks, W <+: V → X (a,V,.any) x ∧ ∀ v, K (a,V,.keep j [] v) k)
    (nu : Numeral u mark) (mk : Mark W u put get)
    (focus : Focus.before (j+1) f) (dem : f.demands j [] u) (cont : K (a,W,f) k) :
    allocated j i last K X a W f (s ◃ mark ◃ put ◃ get) := by
  refine ⟨focus,k,_,_,_,_,cont,?_,numeral_succ np,numeral_succ na,table_replace t na np,
    st mark put get⟩
  exact ⟨u,⟨pos,addr,x,k,tab,s,mark,put,get,np,na,t,st,prev,nu,mk,rfl⟩,dem⟩

private theorem restart_seed {x k pos addr tab s W} {a : I}
    (np : Numeral j pos) (na : Numeral i addr) (t : Table last tab)
    (st : Restart x k pos addr tab s)
    (prev : ∀ V : Marks, W <+: V → X (a,V,.any) x ∧ ∀ v, K (a,V,.keep j [] v) k) :
    Seed (allocated j i last K X a) j W s := by
  intro V e U nu put get
  have ext := e.trans (List.prefix_append V [(put,get)])
  refine restart_give np na t st (fun _ l => prev _ (ext.trans l)) nu ?_ ?_ ?_
    ((prev _ ext).2 _)
  · exact .inr ⟨V.length,rfl,by simp⟩
  · exact ⟨Nat.lt_succ_self _,by simp⟩
  · exact fun _ _ => rfl

theorem born_certified :
    Certified (appendAt ready (j+1) (allocated j i last K X)) (appendAt held j (saved j X))
      j i (born j i last K X) := by
  rintro a W u y ⟨pos,addr,x,k,tab,s,mark,put,get,np,na,t,st,prev,nu,mk,rfl⟩
  constructor
  · intro V e
    exact ⟨pos,addr,x,k,tab,s,mark,put,get,np,na,t,st,fun _ l => prev _ (e.trans l),nu,
      mk.weaken e,rfl⟩
  unfold appendAt
  rw [record_here,record_here]
  exact ⟨pos,addr,x,s,mark,put,get,np,na,nu,mk,restart_seed np na t st prev,
    ⟨trivial,(prev W (List.prefix_refl _)).1⟩,triple_spec _ _ _⟩

theorem allocate_spec {x k pos addr tab W f} {a : I}
    (np : Numeral j pos) (na : Numeral i addr) (t : Table last tab)
    (prev : ∀ V : Marks, W <+: V → X (a,V,.any) x ∧ ∀ v, K (a,V,.keep j [] v) k)
    (focus : Focus.before j f) (cont : K (a,W,f) k) :
    let s := start ◃ x ◃ k ◃ pos ◃ addr ◃ tab
    Seed (allocated j i last K X a) j W s ∧
      allocated j i last K X a W f (s ◃ z ◃ unused ◃ unused) := by
  obtain ⟨self,h,st⟩ := start_spec x k pos addr tab
  have advance (mark put get : Expr) := arg (arg (arg h mark) put) get
  have before {d y V g} (step : Head d y) (a' : allocated j i last K X a V g y) :
      allocated j i last K X a V g d := by
    obtain ⟨b,k,x,p,i,t,c,v,np,na,tab,r⟩ := a'
    exact ⟨b,k,x,p,i,t,c,v,np,na,tab,step.trans r⟩
  constructor
  · intro V e U nu put get
    exact before (advance U put get) (restart_seed np na t st prev V e U nu put get)
  · exact before (advance _ _ _) (restart_give np na t st prev numeral_zero (.inl rfl)
      (Focus.later focus (Nat.le_succ _)) (Focus.fresh focus) cont)

end Languages.SystemF.WithST.NoStrict.Replay
