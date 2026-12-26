import Languages.SystemF.Backtranslation.Heap.History

/-! §8.1, from just before an operation to `Give`. After each operation, establish both continued
validity of references in the continuation and the conditions on each occurrence in the
returned term. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {r n j : Nat} {P : Family I 0} {H : Heap 0}
  {x : Expr} {K X R : Family (Index I) 0}

def Flexible (j : Nat) (K : Family (Index I) 0) :=
  ∀ {a W V f g k}, W <+: V → K (a,W,f) k →
    (g = f ∨ g = .any ∨ (∃ u, g = .keep j [] u) ∨ (∃ u, g = Focus.through j u)) → K (a,V,g) k

theorem Layout.flexible {J birth ready held} (h : Layout (Inside A r n j J birth ready held) x K) :
    Flexible j K := by
  intro a W V f g k e t choice
  refine h.move e ?_ t
  intro b p u o dem
  rcases choice with rfl | rfl | ⟨_,rfl⟩ | ⟨z,rfl⟩
  · exact dem
  · trivial
  · exact fun eq => ((Nat.ne_of_lt o.after) eq).elim
  cases z with
  | any => trivial
  | keep =>
    intro _ eq; subst p
    cases o with
    | read _ _ l => exact (Nat.lt_irrefl _ l).elim

namespace History
variable (h : History A P r n j H)

def Gave (H' : Heap 0) (K : Family (Index I) 0) (x : Expr) :=
  ∃ h' : History A P r n (j+1) H', ∃ T,
    (∀ {s i U}, h.refs s i U → h'.refs s i U) ∧ Layout h'.refs x T ∧
    ∀ {a W f d}, h'.ready a (j+1) W f d → give (j+1) H'.1 h'.last K T a W f d

def AtAction (K : Family (Index I) 0) (action : Index I → Expr → Expr → Prop) :=
  ∀ {a W f d}, h.ready a j W f d → Focus.before j f ∧
    ∃ k code pos addr tab, K (a,W,f) k ∧ action (a,W,f) k code ∧
      Numeral j pos ∧ Numeral H.1 addr ∧ Table h.last tab ∧ Head d (code ◃ pos ◃ addr ◃ tab)

private theorem extendRefs {src after value birth'}
    (same : ∀ i, 0 < h.birth i → birth' i = h.birth i) {s i U} (t : h.refs s i U) :
    Inside A r n (j+1) (record h.J j src) birth' (appendAt h.ready (j+1) after)
      (appendAt h.held j value) s i U := by
  rcases t with (⟨T,e,rfl⟩ | ⟨eq,pos,p,C,o,ok,rfl⟩) | a
  · exact .inl (.inl ⟨T,e,rfl⟩)
  · refine .inl (.inr ?_)
    rw [same i pos]
    exact ⟨eq,pos,p,C,(o.stable fun _ a => (record_prev _ _ a).symm).later (Nat.le_succ _),
      ok.shift o.after,rfl⟩
  · exact .inr a

theorem alloc_step (t : Layout h.refs x X) (flex : Flexible j K)
    (act : h.AtAction K (fun i k code => ∃ y, X i y ∧ code = newCell ◃ y ◃ k)) :
    h.Gave ⟨H.1+1,snoc H.2 x⟩ K (loc r H.1) := by
  let next := allocated j H.1 h.last K X
  have tr (a : I) : Trace (record (h.ready a) (j+1) (next a))
      (record (h.held a) j (saved j X a)) (record h.J j 0) (record h.owner j j)
        (record h.path j []) j := by
    refine (h.trace a).allocate (Nat.sub_add_cancel h.pos).symm
      (fun v _ e => ⟨v.1,t.stable a v.2 e⟩) ?_
    intro W f d u
    obtain ⟨prev,k,_,pos,addr,tab,cont,⟨y,v,rfl⟩,np,na,b,st⟩ := act u
    refine ⟨y,k,pos,addr,tab,np,⟨prev,v⟩,st,allocate_spec np na b ?_ prev cont⟩
    exact fun _ e => ⟨t.move e (fun _ _ => trivial) v,
      fun z => flex e cont (.inr (.inr (.inl ⟨z,rfl⟩)))⟩
  let h' := h.newRef (K := K) t tr
  have ref : h'.refs r H.1 (Replay.newRef j H.1 h.last K X) := by
    refine .inl (.inr ⟨rfl,?_⟩)
    change 0 < record h.birth H.1 j H.1 ∧ _
    simp only [h',History.newRef,record_here]
    exact ⟨h.pos,[],born j H.1 h.last K X,.fresh (Nat.lt_succ_self _),born_certified,rfl⟩
  refine ⟨h',raised (Replay.newRef j H.1 h.last K X),?_,.loc ref,?_⟩
  · exact fun t => h.extendRefs (h.bornAt rfl) t
  intro a W f d v
  change record _ (j+1) (next a) (j+1) W f d at v
  rw [record_here] at v
  obtain ⟨prev,k,y,pos,addr,tab,cont,u,np,na,b,st⟩ := v
  exact ⟨prev,k,y,pos,addr,tab,cont,⟨y,u,(lift_zero y).symm⟩,np,na,b,st⟩

theorem current (known : Known A r) {i} (t : Layout h.refs (loc r i) R) :
    0 < h.birth i ∧ ∃ p C, Origin h.J (h.birth i) p j ∧ Certified h.ready h.held (h.birth i) i C ∧
      ∀ {a W f y}, R (a,W,f) y → ∃ u, C a W u y ∧ f.demands (h.birth i) p u := by
  cases t with
  | loc t =>
    rcases t with (⟨_,e,_⟩ | ⟨_,pos,p,C,o,ok,rfl⟩) | ⟨l,_⟩
    · exact (Nat.lt_irrefl _ (known e).1).elim
    · refine ⟨pos,p,C,o,ok,?_⟩
      rintro a W f _ ⟨y,v,rfl⟩; rw [lift_zero]; exact v
    · omega

def writing (R X : Family (Index I) 0) (i : Index I) (k code : Expr) :=
  ∃ ref y, R i ref ∧ X i y ∧ ∀ addr rd wr, Fields ref addr rd wr →
    Head code (wr ◃ y ◃ (k ◃ WithFix.erase WithFix.identity))

def reading (R : Family (Index I) 0) (i : Index I) (k code : Expr) :=
  ∃ ref, R i ref ∧ ∀ addr rd wr, Fields ref addr rd wr → Head code (rd ◃ k)

private theorem args {x y} (h : Head x y) (pos i last : Expr) :
    Head (x ◃ pos ◃ i ◃ last) (y ◃ pos ◃ i ◃ last) := arg (arg (arg h pos) i) last

theorem write_step (known : Known A r) (i : Fin H.1)
    (ref : Layout h.refs (loc r i) R) (t : Layout h.refs x X)
    (act : h.AtAction K (writing R X)) :
    h.Gave ⟨H.1,fun k => if k = i then x else H.2 k⟩ K (op .unitVal) := by
  obtain ⟨positive,p,C,orig,ok,get⟩ := h.current known ref
  let U : Family (Index I) 0 := exactTerm (lift 0 (WithFix.erase WithFix.identity))
  let next := give (j+1) H.1 (record h.last i j) K U
  have tr (a : I) : Trace (record (h.ready a) (j+1) (next a))
      (record (h.held a) j (saved j X a)) (record h.J j 0) (record h.owner j (h.birth i))
      (record h.path j p) j := by
    refine (h.trace a).write (Nat.sub_add_cancel h.pos).symm positive orig
      (fun v _ e => ⟨v.1,t.stable a v.2 e⟩) ?_
    intro W f d u
    obtain ⟨prev,k,code,pos,addr,tab,cont,⟨z,y,v,w,run⟩,np,na,b,st⟩ := act u
    obtain ⟨id,cert,dem⟩ := get v
    obtain ⟨_,_,idx,_,s,mark,put,read,_,ni,nm,mk,seed,_,fields⟩ := ok cert
    refine ⟨idx,s,mark,put,read,id,y,k ◃ WithFix.erase WithFix.identity,pos,addr,tab,
      mk,dem,nm,np,seed,⟨prev,w⟩,⟨trivial,t.move (List.prefix_refl _) (fun _ _ => trivial) w⟩,
      st.trans (args (run _ _ _ fields) _ _ _),?_⟩
    exact ⟨Focus.later prev (Nat.le_succ _),k,_,_,_,_,cont,(lift_zero _).symm,
      numeral_succ np,na,table_replace b ni np,.refl⟩
  refine ⟨h.write i p next t tr,U,fun v => h.extendRefs (fun _ _ => rfl) v,
    .prim .unitVal (by intro e; cases e),?_⟩
  intro a W f d v
  change record _ (j+1) (next a) (j+1) W f d at v
  rw [record_here] at v
  exact v

theorem read_step (known : Known A r) (i : Fin H.1) (ref : Layout h.refs (loc r i) R)
    (flex : Flexible j K) (act : h.AtAction K (reading R)) :
    h.Gave H K (H.2 i) := by
  obtain ⟨positive,p,C,orig,ok,get⟩ := h.current known ref
  obtain ⟨past,lt,stored,same,_⟩ := h.cell i
  obtain ⟨Q,lay,load⟩ := h.loaded i
  let next := give (j+1) H.1 h.last K Q
  have tr (a : I) : Trace (record (h.ready a) (j+1) (next a)) (record (h.held a) j vacant)
      (record h.J j (h.last i)) (record h.owner j (h.birth i)) (record h.path j p) j := by
    refine (h.trace a).read (Nat.sub_add_cancel h.pos).symm positive orig past lt stored same ?_
    intro W f d u
    obtain ⟨prev,k,code,pos,addr,tab,cont,⟨z,v,run⟩,np,na,b,st⟩ := act u
    obtain ⟨id,cert,dem⟩ := get v
    obtain ⟨_,start,idx,init,s,mark,put,read,nb,ni,nm,mk,seed,initial,fields⟩ := ok cert
    refine ⟨start,idx,init,s,mark,put,read,id,k,pos,addr,tab,mk,dem,nm,np,nb,b ni,seed,
      fun e => e.symm ▸ initial,st.trans (args (run _ _ _ fields) _ _ _),?_,?_⟩
    · intro V e g x val R num
      exact ⟨(load val).1,k,x,_,addr,tab,flex e cont (.inr (.inr (.inr ⟨g,rfl⟩))),
        (load val).2.1,numeral_succ num,na,b,.refl⟩
    · intro V e x val
      exact ⟨Focus.later prev (Nat.le_succ _),k,x,_,addr,tab,flex e cont (.inl rfl),
        (load val).2.2 f prev,numeral_succ np,na,b,.refl⟩
  refine ⟨h.read i p next tr,Q,fun v => h.extendRefs (fun _ _ => rfl) v,
    lay next (fun _ => vacant),?_⟩
  intro a W f d v
  change record _ (j+1) (next a) (j+1) W f d at v
  rw [record_here] at v
  exact v

end History
end Languages.SystemF.WithST.NoStrict.Replay
