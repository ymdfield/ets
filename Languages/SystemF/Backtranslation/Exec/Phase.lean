import Languages.SystemF.Backtranslation.Exec.Event

/-! Computation between heap operations. Descend into the left operand of `bind` by induction on
term size. Ordinary evaluation and continuation calls each consume one step per side. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {P : Family I 0} {r n m j k : Nat} {H : Heap 0}
  {x y : Expr} {fs : List Expr} {X K : Family (Index I) 0} {h : History A P r n j H}

theorem Evaluates.prev (ev : Evaluates (k+1)) : Evaluates k := by
  intro I A n x P a s t
  rcases ev a s t with ⟨f,g⟩ | u
  · exact .inl ⟨f.weaken,fun v => (g v).weaken⟩
  · exact .inr u

def Phase (k : Nat) (A : Locations I) (P : Family I 0) (r n j : Nat) (H : Heap 0)
    (w : Expr) (X K : Family (Index I) 0) :=
  Event A P r n j H w ∨ (Far (.exec r) k (n,H,w) ∧
    ∀ {a y z}, X a y → K a z → Long k (y ◃ newCell ◃ z))

def Execute (k : Nat) := ∀ {I : Type} {A : Locations I} {P r n j H} {h : History A P r n j H}
    {x fs X K}, Known A r → Safe (.exec r) (n,H,stack fs x) →
    Layout h.refs x X → Kont h.refs fs K → h.Doing X K →
    Phase k A P r n j H (stack fs x) X K

theorem give_phase (ih : Execute k) (known : Known A r) (safe : Safe (.exec r) (n,H,stack fs (ret x)))
    (t : Layout h.refs x X) (cont : Kont h.refs fs K) (s : h.Giving X K) :
    Event A P r n j H (stack fs (ret x)) ∨ (Far (.exec r) (k+1) (n,H,stack fs (ret x)) ∧
      ∀ {a y z}, X a y → K a z → Long (k+1) (z ◃ y)) := by
  cases cont with
  | nil =>
    have stop := h.finish known t (by
      intro a W d v
      obtain ⟨_,_,_,_,_,_,rfl,u,_,_,_,step⟩ := s v
      exact ⟨_,_,_,_,u,step⟩)
    obtain ⟨_,l,g⟩ := stop
    refine .inl (.inl ⟨n,H,x,_,Nat.le_of_lt h.active,.refl,l,?_⟩)
    intro i y u; obtain ⟨_,e,v⟩ := g u
    exact ⟨_,e.more_step h.pos,v⟩
  | @cons f fs F L p q =>
    have step : Plus (.exec r) (n,H,stack (f::fs) (ret x)) (n,H,stack fs (f ◃ x)) :=
      Plus.stack fs (x := bindM (ret x) f) ⟨_,.root (.inr (.bindPure n r H x f)),.refl⟩
    have act : h.Doing (applied F X) L := by
      intro a W u d b
      obtain ⟨prev,_,y,pos,addr,tab,⟨z,c,l,v,g⟩,w,n1,n2,tb,st⟩ := s b
      exact ⟨prev,c,_,pos,addr,tab,v,⟨_,⟨z,y,l,w,rfl⟩,rfl⟩,n1,n2,tb,
        st.trans (arg (arg (arg (g y).steps _) _) _)⟩
    rcases ih (h := h) known (safe.after step.steps) (p.app t) q act with e | ⟨l,w⟩
    · exact .inl (e.before step.steps)
    refine .inr ⟨step.far l,?_⟩
    rintro a y z v ⟨f,c,u,b,g⟩
    exact (g y).far (w ⟨f,y,u,v,rfl⟩ b)

private theorem on_value (ih : Execute k) (known : Known A r) (safe : Safe (.exec r) (n,H,stack fs x))
    (t : Layout h.refs x X) (cont : Kont h.refs fs K) (s : h.Doing X K) (v : Demand.value x = true)
    (small : ∀ {y Y L gs}, Safe (.exec r) (n,H,stack gs y) →
      Layout h.refs y Y → Kont h.refs gs L → h.Doing Y L → Demand.size y < Demand.size x →
      Phase (k+1) A P r n j H (stack gs y) Y L) :
    Phase (k+1) A P r n j H (stack fs x) X K := by
  rcases Safe.action (Safe.stack safe) v t with ⟨y,rfl⟩ | ⟨y,f,rfl⟩ | ⟨y,rfl⟩
  · obtain ⟨_,Y,p,q,rfl⟩ := Layout.unapp t
    obtain ⟨ok,rfl⟩ := p.unop
    rw [lift_zero] at s ⊢
    have g : h.Giving Y K := by
      intro a W u d b
      obtain ⟨prev,c,_,pos,addr,tab,w,⟨_,⟨_,z,rfl,l,rfl⟩,rfl⟩,n1,n2,tb,st⟩ := s b
      exact ⟨prev,c,z,pos,addr,tab,w,l,n1,n2,tb,st.trans (arg (arg (arg (pure_action z c) _) _) _)⟩
    rcases give_phase ih known safe q cont g with e | ⟨l,w⟩
    · exact .inl e
    refine .inr ⟨l,?_⟩
    rintro a _ c ⟨_,z,rfl,u,rfl⟩ b
    exact (w u b).before (pure_action z c)
  · obtain ⟨_,F,p,q,rfl⟩ := Layout.unapp t
    obtain ⟨_,Y,b,l,rfl⟩ := p.unapp
    obtain ⟨ok,rfl⟩ := b.unop
    rw [lift_zero] at s ⊢
    have g : h.Doing Y (pushed F K) := by
      refine s.change (L := pushed F K) (action := fun a k code => ∃ y, Y a y ∧ code = y ◃ newCell ◃ k) ?_
      rintro a _ c ⟨_,z,⟨_,w,rfl,v,rfl⟩,u,rfl⟩ b
      obtain ⟨_,p,g⟩ := call_bind u b w
      exact ⟨_,_,p,⟨w,v,rfl⟩,g⟩
    rcases small (gs := f::fs) (y := y) safe l (.cons q cont) g
      (by unfold bindM; simp only [Demand.size_app]; omega) with e | ⟨u,w⟩
    · exact .inl e
    refine .inr ⟨u,?_⟩
    rintro a _ c ⟨_,z,⟨_,d,rfl,v,rfl⟩,u,rfl⟩ b
    obtain ⟨_,p,g⟩ := call_bind u b d
    exact (w v p).before g
  · obtain ⟨_,Y,p,q,rfl⟩ := Layout.unapp t
    obtain ⟨ok,rfl⟩ := p.unop
    rw [lift_zero] at s
    refine .inl (History.Gave.event (h := h) (h.alloc_step q cont.flexible ?_) cont
      ⟨_,.root (.inr (.newRef n r H y)),.refl⟩)
    refine s.change (L := K) (action := fun i c code => ∃ y, Y i y ∧ code = newCell ◃ y ◃ c) ?_
    rintro a _ c ⟨_,d,rfl,v,rfl⟩ b
    exact ⟨_,_,b,⟨d,v,rfl⟩,new_action d c⟩

private theorem on_pending (ih : Execute k) (ev : Evaluates (k+1)) (known : Known A r)
    (safe : Safe (.exec r) (n,H,stack fs x)) (t : Layout h.refs x X)
    (cont : Kont h.refs fs K) (s : h.Doing X K) (no : Demand.value x = false) :
    Phase (k+1) A P r n j H (stack fs x) X K := by
  let F : Demand.Frame .eval (.exec r) := .inr (.ordinary r H)
  have valid : Known h.refs n := Known.retired (Known.inside known) h.active
  rcases ev valid (@Safe.inside .eval (.exec r) (n,x) F (Safe.stack safe)) t with
    ⟨l,u⟩ | ⟨m,v,le,st,b,g⟩
  · exact .inr ⟨Far.stack fs (x := x) (l.under F),fun t _ => ((u t).arg _).arg _⟩
  have step : Plus (.exec r) (n,H,stack fs x) (m,H,stack fs v) :=
    Plus.stack fs (x := x) (y := v) ((Plus.of_ne st (by
      intro e; cases e; exact Bool.noConfusion (no.symm.trans b))).under F)
  have safe' : Safe (.exec r) (m,H,stack fs v) := safe.after step.steps
  have c : Kont (h.grow le).refs fs K := cont.mono fun a => h.grows le (.inl a)
  cases g with
  | plain q reach adv =>
    rcases ih (h := h.grow le) known safe' (q.mono (h.grows le)) c (s.next le reach)
      with e | ⟨l,u⟩
    · exact .inl (e.before step.steps)
    refine .inr ⟨step.far l,?_⟩
    intro a y z p r
    obtain ⟨_,w,v⟩ := adv no p
    exact ((w.arg _).arg _).far (u v r)
  | @bool flag =>
    have t := Layout.prim (A := h.refs) (m := 0) (.boolVal flag) (by intro e; cases e)
    rcases Safe.action (Safe.stack safe') b t with ⟨_,e⟩ | ⟨_,_,e⟩ | ⟨_,e⟩ <;> cases e
  | @read u i R l get =>
    obtain ⟨eq,lt⟩ := Safe.get (Safe.stack safe')
    subst u
    let addr : Fin H.1 := ⟨i,lt⟩
    have a : (h.grow le).AtAction K (History.reading R) := by
      refine s.change (L := K) (action := History.reading R) ?_
      intro a y z p q
      obtain ⟨w,v,g⟩ := get p
      exact ⟨z,_,q,⟨w,v,fun i rd wr d => g i rd wr d z⟩,.refl⟩
    have gave := (h.grow le).read_step known addr (l.mono (h.grows le)) c.flexible a
    exact .inl (Event.before step.steps (gave.event c
      ⟨_,.root (.inr (.get m r H addr r)),.refl⟩))
  | @write u i R y Y l q put =>
    have a : Safe (.exec r) (m,H,setRef (loc u i) y) := @Safe.inside (.exec r) (.exec r) (m,H,setRef (loc u i) y)
      (.inr (.underBind r (Untyped.lam (op .pure ◃ op .unitVal)))) (Safe.stack safe')
    obtain ⟨eq,lt⟩ := Safe.set a
    subst u
    let addr : Fin H.1 := ⟨i,lt⟩
    have act : (h.grow le).AtAction K (History.writing R Y) := by
      refine s.change (L := K) (action := History.writing R Y) ?_
      intro a y z p q
      obtain ⟨w,d,v,b,g⟩ := put p
      exact ⟨z,_,q,⟨w,d,v,b,fun i rd wr f => g i rd wr f z⟩,.refl⟩
    have gave := (h.grow le).write_step known addr (l.mono (h.grows le)) (q.mono (h.grows le)) act
    exact .inl (Event.before step.steps (gave.event c (put_step m r H addr y)))

theorem exec_phase (ev : Evaluates k) : Execute k := by
  induction k with
  | zero => exact fun _ _ _ _ _ => .inr ⟨trivial,fun _ _ => trivial⟩
  | succ k ih =>
    have prev : Execute k := ih (Evaluates.prev ev)
    intro I A P r n j H h x fs X K known safe t cont s
    suffices ∀ d, ∀ {y Y L gs}, Safe (.exec r) (n,H,stack gs y) →
        Layout h.refs y Y → Kont h.refs gs L → h.Doing Y L → Demand.size y < d →
        Phase (k+1) A P r n j H (stack gs y) Y L from
      this _ safe t cont s (Nat.lt_succ_self _)
    intro d
    induction d with
    | zero => intro _ _ _ _ _ _ _ _ l; omega
    | succ d sm =>
      intro y Y L gs ok a b u lt
      cases v : Demand.value y with
      | false => exact on_pending prev ev known ok a b u v
      | true =>
        exact on_value prev known ok a b u v (fun g q c w l =>
          sm g q c w (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ lt)))

end Languages.SystemF.WithST.NoStrict.Replay
