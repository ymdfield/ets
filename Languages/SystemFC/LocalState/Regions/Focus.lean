import Languages.SystemFC.LocalState.Typing.Static
import Languages.SystemFC.LocalState.Regions.Access
import Languages.SystemFC.Safety.Typing.Types

/-! Regions visible at evaluation positions. Since `Stack.wrap` imposes a universal condition on
`unstacked` configurations outside the hole, retain a witness for this predicate during
induction as well. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime

variable {g : WithPrelude source} {w : World ops} {i j : ST.Mode ops}

local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)

/-- Check locations, heaps and cast evidence in subtrees visited by evaluation. Derive state type
equality for allocation from casts along the path. -/
def present (w : World ops) : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) f => present w (f true) ∧ present w (f false)
  | ⟨.tm,_⟩, .node (.inr (.inl (.tabs _))) f => present w (f ())
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) f
  | ⟨.tm,_⟩, .node (.inr (.inl .capp)) f => present w (f true)
  | ⟨.tm,_⟩, .node (.inr (.inl .castTm)) f => present w (f true) ∧ ∃ d, plain w d (f false)
  | ⟨.tm,_⟩, .node (.inr (.inl (.cases ..))) f => present w (f (.inl false))
  | ⟨.tm,γ⟩, .node (.inr (.inr (.inr (.loc r i)))) f =>
    World.issued w r ∧ ∀ t, r = .retired t →
      ∃ d, World.lookup w d t i (n := γ .ty trivial) = some (inScope (f ()))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .getST))) f => present w (f (.inr ()))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .setST))) f => present w (f (.inr true))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) f => present w (f true)
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run r _)))) f =>
    w[r]? = some .live ∧ present w (f (.inr (.inr ())))
  | _,_ => True
termination_by structural _ x => x

theorem present_of_plain {i} {x : Tree (S).container i} {d} (p : plain w d x) : present w x := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    rcases a with v | a | a | a <;> try trivial
    all_goals cases a <;> try trivial
    case app => exact ⟨ih true (p true),ih false (p false)⟩
    case tabs => exact ih () (p ())
    case tapp | capp | seq => exact ih true (p true)
    case castTm => exact ⟨ih true (p true),d,p false⟩
    case cases => exact ih (.inl false) (p (.inl false))
    case getST => exact ih (.inr ()) (p (.inr ()))
    case setST => exact ih (.inr true) (p (.inr true))
    case loc =>
      rename_i r j
      cases r with
      | live => exact ⟨p.1,fun _ e => nomatch e⟩
      | retired r =>
        have e := p.1
        change World.lookup w d r j (n := γ .ty trivial) = some _ at e
        refine ⟨?_,by intro _ eq; cases eq; exact ⟨d,e⟩⟩
        cases a : w[r]? with
        | none => simp [World.lookup,a] at e
        | some t =>
          cases t with
          | live => simp [World.lookup,a] at e
          | retired => exact ⟨_,_,_,_,a⟩

def Present (w : World ops) : ∀ i, ST.Config ops i → Prop
  | .inl .top, x => present w x
  | .inl (.eval ..), x | .inl (.val ..), x => present w x
  | .inr (.exec _ _ _ _ r), (_,x) => w[r]? = some .live ∧ present w x

theorem present_unstacked {x : ST.Config ops i} (h : unstacked w i x) : Present w i x := by
  rcases i with (_|_|_) | ⟨_⟩
  all_goals first | exact present_of_plain h | exact ⟨h.1,present_of_plain h.2.2⟩

private theorem scope_present {γ δ : V.Scope .tm} (x : (S).Term .tm γ) (p : γ = δ) :
    present w (inScope x p) ↔ present w x := by cases p; rfl

private theorem child (x : Tm ops (n+b) u m) :
    present w (inScope x (δ := V.scopes.down (s := .tm) (slot .tm b 0 0) (scope n u m))) ↔
      present w x := scope_present ..

variable {x y : Tm ops n u m}
theorem present_app : present w (app x y) ↔ present w x ∧ present w y :=
  and_congr (child (b := 0) x) (child (b := 0) y)
theorem present_tapp (a) : present w (tapp x a) ↔ present w x := child (b := 0) x
theorem present_capp (a) : present w (capp x a) ↔ present w x := child (b := 0) x
theorem present_cast (a) : present w (castTm x a) ↔ present w x ∧ ∃ d, plain w d a := by
  have same {γ δ : V.Scope .co} (x : (S).Term .co γ) (e : γ = δ) :
      (∃ d, plain w d (inScope x e)) ↔ ∃ d, plain w d x := by cases e; rfl
  exact and_congr (child (b := 0) x) (same a _)
theorem present_tabs (k) (t : Tm ops (n+1) u m) : present w (tabs k t) ↔ present w t :=
  child (b := 1) t
theorem present_cases (ks : Alternatives z) (b c d A rhs) :
    present w (cases ks b c d A x rhs) ↔ present w x := child (b := 0) x
theorem present_get (s a) : present w (getST s a x) ↔ present w x := child (b := 0) x
theorem present_set (s a) : present w (setST s a x y) ↔ present w x := child (b := 0) x
theorem present_seq : present w (Runtime.seq x y) ↔ present w x := child (b := 0) x
theorem present_run (r) (z : State ops n u m) :
    present w (closeRun r z) ↔ w[r]? = some .live ∧ present w z.2 :=
  and_congr Iff.rfl (child (b := 0) z.2)

theorem present_match {r i B} (a : Matches (loc r i B) x) (h : present w x) :
    World.issued w r ∧ ∀ t, r = .retired t → ∃ d, World.lookup w d t i = some B := by
  suffices p : present w (loc (u := u) (m := m) r i B) by
    refine ⟨p.1,fun t e => ?_⟩
    obtain ⟨d,h⟩ := p.2 t e
    exact ⟨d,h.trans (congrArg some Base.scopeRoundTrip)⟩
  cases a
  · exact h
  · exact ((present_cast _).mp h).1

theorem present_compare {s A} (h : present w (eqSTRef s A x y)) : present w x ∧ present w y := by
  rw [eqSTRef,present_app,present_app] at h
  exact ⟨h.1.2,h.2⟩

theorem present_frame (f : Frames g i j) {a : ST.Config ops i}
    (h : Present w j (act g f a)) :
    Present w i a ∧ ∀ b, Present w i b → Present w j (act g f b) := by
  rcases f with ⟨f|e⟩ | f | e
  · cases f
    case observe => exact ⟨h,fun _ p => p⟩
    case sTAbsCong => exact ⟨(present_tabs ..).mp h,fun _ p => (present_tabs ..).mpr p⟩
    case sAppCong =>
      obtain ⟨p,q⟩ := present_app.mp h
      exact ⟨p,fun _ z => present_app.mpr ⟨z,q⟩⟩
    case sTAppCong => exact ⟨(present_tapp ..).mp h,fun _ p => (present_tapp ..).mpr p⟩
    case sCAppCong => exact ⟨(present_capp ..).mp h,fun _ p => (present_capp ..).mpr p⟩
    case sCastCong =>
      obtain ⟨a,b⟩ := (present_cast ..).mp h
      exact ⟨a,fun _ p => (present_cast ..).mpr ⟨p,b⟩⟩
    case sCaseCong => exact ⟨(present_cases ..).mp h,fun _ p => (present_cases ..).mpr p⟩
  · cases e
  · cases f
    case underRun => exact ⟨(present_run ..).mp h,fun _ p => (present_run ..).mpr p⟩
    case ordinary => exact ⟨h.2,fun _ p => ⟨h.1,p⟩⟩
    case underBind =>
      obtain ⟨l,k⟩ := present_app.mp h.2
      obtain ⟨d,p⟩ := present_app.mp l
      exact ⟨⟨h.1,p⟩,fun _ z => ⟨z.1,present_app.mpr ⟨present_app.mpr ⟨d,z.2⟩,k⟩⟩⟩
    case underCast =>
      obtain ⟨a,b⟩ := (present_cast ..).mp h.2
      exact ⟨⟨h.1,a⟩,fun _ z => ⟨z.1,(present_cast ..).mpr ⟨z.2,b⟩⟩⟩
    case matchRead | eqRight =>
      obtain ⟨l,p⟩ := present_app.mp h
      exact ⟨p,fun _ z => present_app.mpr ⟨l,z⟩⟩
    case matchWrite | eqLeft =>
      obtain ⟨l,k⟩ := present_app.mp h
      obtain ⟨d,p⟩ := present_app.mp l
      exact ⟨p,fun _ z => present_app.mpr ⟨present_app.mpr ⟨d,z⟩,k⟩⟩
    case forceGet => exact ⟨(present_get ..).mp h.2,fun _ p => ⟨h.1,(present_get ..).mpr p⟩⟩
    case forceSet => exact ⟨(present_set ..).mp h.2,fun _ p => ⟨h.1,(present_set ..).mpr p⟩⟩
    case seqFirst => exact ⟨present_seq.mp h,fun _ p => present_seq.mpr p⟩
  · cases e

theorem present_stack {x : ST.Config ops i} (h : Stacked g w i x) :
    Present w i x ∧ ∃ y, unstacked w i y := by
  induction h with
  | focus a _ => exact ⟨present_unstacked a,_,a⟩
  | wrap f ok _ ih =>
    obtain ⟨p,y,u⟩ := ih
    exact ⟨(present_frame f (present_unstacked (ok y u))).2 _ p,_,ok y u⟩
  | underRun _ ih =>
    exact ⟨(present_run ..).mpr ih.1,unitVal,fun i => nomatch i⟩
  | underTabs _ ih =>
    exact ⟨(present_tabs ..).mpr ih.1,unitVal,fun i => nomatch i⟩

abbrev enclose (E : Ctx (Frames g) i j) (a : World ops × ST.Config ops i) :=
  ETS.plug (Frame := (WithST g).dyn.Frame) (C := (WithST g).dyn.Config) (WithST g).dyn.fill E a

theorem present_context (E : Ctx (Frames g) i j) (a : World ops × ST.Config ops i)
    (h : Present (enclose E a).1 j (enclose E a).2) : Present a.1 i a.2 := by
  induction E with
  | hole => exact h
  | wrap f _ ih => exact ih (present_frame f h).1

theorem context_world (E : Ctx (Frames g) i j) (a : World ops × ST.Config ops i) :
    (enclose E a).1 = a.1 := by
  induction E with
  | hole => rfl
  | wrap _ _ ih => exact ih

/-- No retired ID can be the region of any execution judgment in a subsequent typed configuration. -/
theorem no_retired_exec {Γ : Env ops n u m} {r t : Nat}
    {z : State ops n u m} {A : ST.Spec ops j} {a : World ops × ST.Config ops j}
    (E : Ctx (Frames g) (exec n u m Γ r) j)
    (s : (WithST g).dyn.Steps j a (enclose E (w,z)))
    (endRegion : World.issued a.1 (.retired t))
    (ok : OK (WithST g) j (enclose E (w,z)) A) : r ≠ t := by
  have p := present_context E (w,z) (present_stack (ok_iff.mp ok).1).1
  have h := (no_reissue s endRegion).2
  rw [context_world] at h
  rintro rfl
  exact h p.1

end Languages.SystemFC.WithST
