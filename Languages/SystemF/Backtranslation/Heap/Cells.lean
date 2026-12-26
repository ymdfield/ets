import Languages.SystemF.Backtranslation.Heap.Layout
import Languages.SystemF.Backtranslation.Replay.Trace

/-! §8.2. Inner computations cannot change outer indices. For references to completed regions
retain only the address condition for comparison. For each occurrence in the current region
require recovery of the post-allocation restart point, initial term and mark, plus a read
path. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app

abbrev Index (I : Type) := I × Marks × Focus
abbrev Copies (I : Type) := I → Marks → Nat → Expr → Prop
variable {I : Type} {A : Locations I} {r n i j b k l m : Nat}
  {J birth : Nat → Nat} {ready held : I → Rep} {C : Copies I} {p : List Nat}

def Address (i : Nat) (x : Expr) := ∃ a rd wr, Numeral i a ∧ Fields x a rd wr

def Known (A : Locations I) (r : Nat) :=
  ∀ {s i P}, A s i P → s < r ∧ ∀ {a x}, P a x → Address i x

def Retired (A : Locations I) (r n : Nat) : Locations I := fun s i P =>
  A s i P ∨ (r ≤ s ∧ s < n ∧ P = fun _ => Address i)

theorem Known.retired (h : Known A r) (lt : r ≤ n) : Known (Retired A r n) n := by
  rintro s i P (a | ⟨_,l,rfl⟩)
  · exact ⟨Nat.lt_of_lt_of_le (h a).1 lt,(h a).2⟩
  · exact ⟨l,fun t => t⟩

def Certified (ready held : I → Rep) (b i : Nat) (C : Copies I) :=
  ∀ {a W u x}, C a W u x →
    (∀ {V}, W <+: V → C a V u x) ∧
    ∃ pos addr init s mark put get, Numeral b pos ∧ Numeral i addr ∧ Numeral u mark ∧
      Mark W u put get ∧ Seed (ready a (b+1)) b W s ∧ held a b W .any init ∧
      Fields x addr (reader ◃ pos ◃ addr ◃ init ◃ s ◃ mark ◃ put ◃ get)
        (writer ◃ addr ◃ s ◃ mark ◃ put)

def marked (C : Copies I) (b : Nat) (p : List Nat) : Family (Index I) 0 :=
  fun (a,W,f) x => ∃ u, C a W u x ∧ f.demands b p u

def LocalRefs (A : Locations I) (r j : Nat) (J birth : Nat → Nat)
    (ready held : I → Rep) : Locations (Index I) := fun s i P =>
  (∃ Q, A s i Q ∧ P = fun t => Q t.1) ∨
  (s = r ∧ 0 < birth i ∧ ∃ p C, Origin J (birth i) p j ∧
    Certified ready held (birth i) i C ∧ P = marked C (birth i) p)

theorem Known.inside (h : Known A r) : Known (LocalRefs A r j J birth ready held) (r+1) := by
  rintro s i P (⟨Q,a,rfl⟩ | ⟨rfl,_,p,C,_,ok,rfl⟩)
  · exact ⟨Nat.lt_succ_of_lt (h a).1,fun t => (h a).2 t⟩
  · refine ⟨Nat.lt_succ_self _,?_⟩
    rintro ⟨a,W,f⟩ x ⟨u,v,_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,num,_,_,_,_,t⟩ := ok v
    exact ⟨_,_,_,num,t⟩

abbrev Inside (A : Locations I) (r n j : Nat) (J birth : Nat → Nat)
    (ready held : I → Rep) :=
  Retired (LocalRefs A r j J birth ready held) (r+1) n

variable {x : Term m} {P : Family (Index I) m}

theorem Layout.enter {U} (h : Layout A x U) :
    ∃ Q, Layout (Inside A r n j J birth ready held) x Q ∧
      ∀ {a W f y}, U a y → Q (a,W,f) y := by
  obtain ⟨Q,t,u⟩ := h.transport (D := Inside A r n j J birth ready held)
    (fun a b => a = b.1) (by
      intro s i T e
      exact ⟨_,.inl (.inl ⟨T,e,rfl⟩),fun eq h => eq ▸ h⟩)
  exact ⟨_,t,fun h => u rfl h⟩

theorem Layout.leave (a : Known A r) (lt : r < n)
    (h : Layout (Inside A r n j J birth ready held) x P) :
    ∃ Q, Layout (Retired A r n) x Q ∧ ∀ {i W f y}, P (i,W,f) y → Q i y := by
  have valid : Known (Inside A r n j J birth ready held) n := Known.retired (Known.inside a) lt
  obtain ⟨Q,t,u⟩ := h.transport (D := Retired A r n) (fun a b => a.1 = b) (by
    intro s i U e
    have v := valid e
    rcases e with (⟨T,ext,rfl⟩ | ⟨rfl,_⟩) | ⟨l,_⟩
    · exact ⟨_,.inl ext,fun eq h => eq ▸ h⟩
    · exact ⟨_,.inr ⟨Nat.le_refl _,lt,rfl⟩,fun _ h => v.2 h⟩
    · exact ⟨_,.inr ⟨by omega,v.1,rfl⟩,fun _ h => v.2 h⟩)
  exact ⟨_,t,fun h => u rfl h⟩

def Focus.before (j : Nat) : Focus → Prop
  | .any => True
  | .keep b p _ => b < j ∧ ∀ r ∈ p, r < j

theorem Focus.carry {u f} (h : Focus.before j f) : Focus.demands b (j::p) u f := by
  cases f with
  | any => trivial
  | keep d q v =>
    intro _ e; subst q
    exact False.elim (Nat.lt_irrefl _ (h.2 j (by simp)))

theorem Focus.fresh {u f} (h : Focus.before j f) : Focus.demands j [] u f := by
  cases f with
  | any => trivial
  | keep d q v => exact fun e => False.elim ((Nat.ne_of_lt h.1) e.symm)

theorem Focus.through_before {f} (h : Focus.before k f) (l : k < j) :
    Focus.before (j+1) (f.through j) := by
  cases f with
  | any => trivial
  | keep b p u =>
    obtain ⟨a,c⟩ := h
    refine ⟨by omega,?_⟩
    intro r e
    rcases List.mem_cons.mp e with rfl | v
    · omega
    · have := c r v; omega

theorem Layout.move (h : Layout (Inside A r n j J birth ready held) x P)
    {a : I} {W V : Marks} {f g : Focus} {y} (e : W <+: V)
    (move : ∀ {b p u}, Origin J b p j → f.demands b p u → g.demands b p u)
    (t : P (a,W,f) y) : P (a,V,g) y := by
  refine h.preserve ?_ t
  rintro s i U ((⟨Q,_,rfl⟩ | ⟨_,_,p,C,o,ok,rfl⟩) | ⟨_,_,rfl⟩) z a
  · exact a
  · obtain ⟨u,v,w⟩ := a
    exact ⟨_,(ok v).1 e,move o w⟩
  · exact a

def atIndex (P : Family (Index I) 0) (a : I) : At := fun W f => P (a,W,f)

theorem Layout.stable {x : Expr} {P} (h : Layout (Inside A r n j J birth ready held) x P)
    (a : I) : Stable (atIndex P a) := fun t _ e => h.move e (fun _ u => u) t

theorem Layout.read (h : Layout (Inside A r n k J birth ready held) x P)
    (lt : k < j) :
    ∃ Q, Layout (Inside A r n (j+1) (record J j k) birth ready held) x Q ∧
      ∀ {a W f g y}, P (a,W,f) y →
        (g = f.through j ∨ g.before j) → Q (a,W,g) y := by
  let R := fun a b : Index I => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
    (b.2.2 = a.2.2.through j ∨ b.2.2.before j)
  obtain ⟨Q,t,u⟩ := h.transport (D := Inside A r n (j+1) (record J j k) birth ready held) R (by
    rintro s i U ((⟨T,e,rfl⟩ | ⟨eq,pos,p,C,o,ok,rfl⟩) | ⟨a,b,rfl⟩)
    · exact ⟨_,.inl (.inl ⟨T,e,rfl⟩),fun l h => l.1 ▸ h⟩
    · have next : Origin (record J j k) (birth i) (j::p) (j+1) := by
        apply Origin.read _ _ (Nat.lt_succ_self _)
        · rw [record_here]; exact o.stable fun _ l => (record_prev _ _ (by omega)).symm
        · rw [record_here]; exact lt
      refine ⟨_,.inl (.inr ⟨eq,pos,_,C,next,ok,rfl⟩),?_⟩
      rintro ⟨a,W,f⟩ ⟨d,V,g⟩ y ⟨e,v,c⟩ ⟨u,mk,dem⟩
      change a = d at e; change W = V at v; subst d V
      refine ⟨u,mk,?_⟩
      change g = f.through j ∨ g.before j at c
      rcases c with rfl | prev
      · cases f with
        | any => trivial
        | keep => exact fun e l => dem e (List.cons.inj l).2
      · exact Focus.carry prev
    · exact ⟨_,.inr ⟨a,b,rfl⟩,fun _ v => v⟩)
  exact ⟨_,t,fun {a W f g y} v c => u (a := (a,W,f)) (b := (a,W,g)) ⟨rfl,rfl,c⟩ v⟩

theorem Focus.later {f} (h : Focus.before k f) (le : k ≤ j) : Focus.before j f := by
  cases f with
  | any => trivial
  | keep =>
    obtain ⟨a,c⟩ := h
    exact ⟨by omega,fun _ v => Nat.lt_of_lt_of_le (c _ v) le⟩

theorem Mark.weaken {W V u put get} (h : Mark W u put get) (e : W <+: V) :
    Mark V u put get := by
  rcases h with rfl | ⟨k,a,b⟩
  · exact .inl rfl
  obtain ⟨_,rfl⟩ := e
  exact .inr ⟨k,a,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).choose]; exact b⟩

def appendAt (ready : I → Rep) (j : Nat) (next : I → At) : I → Rep :=
  fun a => record (ready a) j (next a)

theorem Certified.shift {after value : I → At}
    (h : Certified ready held b i C) (lt : b < j) :
    Certified (appendAt ready (j+1) after) (appendAt held j value) b i C := by
  intro a W u x t
  unfold appendAt
  rw [record_prev _ _ (Nat.succ_lt_succ lt),record_prev _ _ lt]
  exact h t

theorem Layout.step (h : Layout (Inside A r n k J birth ready held) x P)
    {src} {after value : I → At} {birth' : Nat → Nat}
    (le : k ≤ j) (same : ∀ i, 0 < birth i → birth' i = birth i) (later : k ≤ l) :
    Layout (Inside A r n l (record J j src) birth' (appendAt ready (j+1) after)
      (appendAt held j value)) x P := by
  apply h.mono
  rintro s i U ((⟨T,e,rfl⟩ | ⟨eq,pos,p,C,o,ok,rfl⟩) | ⟨a,b,rfl⟩)
  · exact .inl (.inl ⟨T,e,rfl⟩)
  · refine .inl (.inr ?_)
    rw [same i pos]
    exact ⟨eq,pos,p,C,(o.stable fun _ a => (record_prev _ _ (by omega)).symm).later later,
      ok.shift (Nat.lt_of_lt_of_le o.after le),rfl⟩
  · exact .inr ⟨a,b,rfl⟩

end Languages.SystemF.WithST.NoStrict.Replay
