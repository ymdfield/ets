import Languages.SystemF.Backtranslation.Exec.Stack

/-! A segment ends at a return to `runST` or when passing a value to a continuation immediately
after a heap operation. The latter always extends the history by one. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased Demand
local infixl:70 " ◃ " => Untyped.app
variable {I : Type} {A : Locations I} {P : Family I 0} {r n m j k t i : Nat} {H G : Heap 0}
  {x y w : Expr} {fs : List Expr} {X K R : Family (Index I) 0}

private def Operation (x : Expr) :=
  (∃ y, x = ret y) ∨ (∃ y f, x = bindM y f) ∨ (∃ y, x = newSTRef y) ∨
    (∃ y, x = getRef y) ∨ (∃ y z, x = setRef y z)

private theorem exec_root {z w : Config (.exec r)} (s : WithST.dyn.root (.exec r) z w) :
    Operation z.2.2 ∧ (match form z.2.2 with
      | .app f x => match form f with
        | .get => ∃ t i, x = loc t i ∧ i < z.2.1.1
        | .app g a => match form g with
          | .set => ∃ t i, a = loc t i ∧ i < z.2.1.1
          | _ => True
        | _ => True
      | _ => True) := by
  rcases s with h | h
  · cases h
  cases h with
  | bindPure => exact ⟨.inr (.inl ⟨_,_,rfl⟩),trivial⟩
  | newRef => exact ⟨.inr (.inr (.inl ⟨_,rfl⟩)),trivial⟩
  | get _ _ _ i => exact ⟨.inr (.inr (.inr (.inl ⟨_,rfl⟩))),_,_,rfl,i.isLt⟩
  | set _ _ _ i => exact ⟨.inr (.inr (.inr (.inr ⟨_,_,rfl⟩))),_,_,rfl,i.isLt⟩

private theorem active_op (h : Safe (.exec r) (n,H,x)) (v : value x = true) : Operation x := by
  by_cases go : ready (.exec r) (n,H,x) = false
  · by_cases e : focus (.exec r) (n,H,x) = none
    · obtain ⟨_,t⟩ := h.root go (by rw [e]; intros; contradiction)
      exact (exec_root t).1
    simp only [focus,v,↓reduceIte] at e
    have a := source_form x
    split at e
    · rename_i f y l; rw [l] at a
      have b := source_form f
      split at e
      · rename_i u; rw [u] at b
        exact .inr (.inr (.inr (.inl ⟨y,by rw [a,b]; rfl⟩)))
      · rename_i g d u; rw [u] at b
        have c := source_form g
        split at e
        · rename_i z; rw [z] at c
          exact .inr (.inl ⟨d,y,by rw [a,b,c]; rfl⟩)
        · rename_i z; rw [z] at c
          exact .inr (.inr (.inr (.inr ⟨d,y,by rw [a,b,c]; rfl⟩)))
        · contradiction
      · contradiction
    · contradiction
  · simp only [ready] at go
    have a := source_form x
    split at go
    · rename_i f y l; rw [l] at a
      have b := source_form f
      split at go
      · rename_i u; rw [u] at b
        exact .inl ⟨y,by rw [a,b]; rfl⟩
      · contradiction
    · contradiction

theorem Safe.action (h : Safe (.exec r) (n,H,x)) (v : value x = true)
    (p : Layout A x P) : (∃ y, x = ret y) ∨ (∃ y f, x = bindM y f) ∨ (∃ y, x = newSTRef y) := by
  rcases active_op h v with a | b | c | ⟨y,rfl⟩ | ⟨y,z,rfl⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr c)
  · obtain ⟨_,_,t,_⟩ := Layout.unapp p; cases t
  · obtain ⟨_,_,t,_⟩ := Layout.unapp p
    obtain ⟨_,_,l,_⟩ := t.unapp; cases l

theorem Safe.get (h : Safe (.exec r) (n,H,getRef (loc t i))) : t = r ∧ i < H.1 := by
  obtain ⟨_,s⟩ := h.root rfl (by intro p hp; cases hp; rfl)
  have a : ∃ u l, loc (m := 0) t i = loc u l ∧ l < H.1 := (exec_root s).2
  obtain ⟨_,_,e,b⟩ := a
  obtain ⟨rfl,rfl⟩ := Form.location.inj (congrArg form e)
  have ok := (h .refl).2 (.root (.inr (.get n r H ⟨i,b⟩ t)))
  change (true && decide (t = r ∧ i < H.1)) = true at ok
  simpa using ok

theorem Safe.set (h : Safe (.exec r) (n,H,setRef (loc t i) x)) : t = r ∧ i < H.1 := by
  obtain ⟨_,s⟩ := h.root rfl (by intro p hp; cases hp; rfl)
  have a : ∃ u l, loc (m := 0) t i = loc u l ∧ l < H.1 := (exec_root s).2
  obtain ⟨_,_,e,b⟩ := a
  obtain ⟨rfl,rfl⟩ := Form.location.inj (congrArg form e)
  have ok := (h .refl).2 (.root (.inr (.set n r H ⟨i,b⟩ t x)))
  change (true && decide (t = r ∧ i < H.1)) = true at ok
  simpa using ok

def Finished (A : Locations I) (P : Family I 0) (r n : Nat) (H : Heap 0) (x : Expr) :=
  ∃ m G y Q, r ≤ m ∧ WithST.dyn.Steps (.exec r) (n,H,x) (m,G,ret y) ∧
    Layout (Retired A r m) y Q ∧ ∀ {a u}, P a u →
      ∃ v, More (WithFix.erase handler.val ◃ u) v ∧ Q a v

def Event (A : Locations I) (P : Family I 0) (r n j : Nat) (H : Heap 0) (x : Expr) :=
  Finished A P r n H x ∨ ∃ m G w, ∃ h' : History A P r m (j+1) G,
    Plus (.exec r) (n,H,x) (m,G,w) ∧ h'.Handed w

theorem Event.before (s : WithST.dyn.Steps (.exec r) (n,H,x) (m,G,y))
    (h : Event A P r m j G y) : Event A P r n j H x := by
  rcases h with ⟨_,_,_,_,l,t,u⟩ | ⟨_,_,_,h,t,u⟩
  · exact .inl ⟨_,_,_,_,l,s.trans t,u⟩
  · exact .inr ⟨_,_,_,h,t.before s,u⟩

theorem History.Gave.event {h : History A P r n j H} (gave : h.Gave G K y)
    (cont : Kont h.refs fs K) (s : Plus (.exec r) (n,H,x) (n,G,ret y)) :
    Event A P r n j H (stack fs x) := by
  obtain ⟨h',T,ext,l,g⟩ := gave
  exact .inr ⟨_,_,_,h',s.stack fs,fs,y,T,K,rfl,l,cont.mono ext,g⟩

theorem put_step (n r : Nat) (H : Heap 0) (i : Fin H.1) (x : Expr) :
    Plus (.exec r) (n,H,putBack r i x)
      (n,⟨H.1,fun k => if k = i then x else H.2 k⟩,ret (op .unitVal)) := by
  let b : Term 1 := op .pure ◃ op .unitVal
  let G : Heap 0 := ⟨H.1,fun k => if k = i then x else H.2 k⟩
  have a : WithST.dyn.Step (.exec r) (n,H,setRef (loc r i) x) (n,G,ret (loc r i)) :=
    .root (.inr (.set n r H i r x))
  have t := Local.beta n b (loc r i)
  unfold b at t; rw [subst_app,subst_op,subst_op] at t
  exact ⟨_,.under (D := WithST.dyn) (i := .exec r) (j := .exec r) (.inr (.underBind r (Untyped.lam b))) a,
    .cons (.root (.inr (.bindPure n r G (loc r i) (Untyped.lam b))))
      (.cons (.under (D := WithST.dyn) (i := .eval) (j := .exec r) (.inr (.ordinary r G)) t) .refl)⟩

end Languages.SystemF.WithST.NoStrict.Replay
