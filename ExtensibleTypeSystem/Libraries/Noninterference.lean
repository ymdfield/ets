import ExtensibleTypeSystem.Libraries.Mode

/-! Invert a step at an unfinished position. The same inversion determines the root observation
of a single step and extracts a segment of unchanged length and trace from a context. -/
namespace ETS.Dynamics
variable {D : Dynamics} {A : Type} {record : ∀ i, D.Config i → D.Config i → A → A}
  (pending : ∀ i, D.Config i → Prop)
  (wrap : ∀ {i j} (f : D.Frame i j) {x}, pending i x → pending j (D.fill f x))
  (invert : ∀ {i j x a z b} (f : D.Frame i j), pending i x →
    D.Tick record j (D.fill f x) a z b → ∃ y, D.Tick record i x a y b ∧ z = D.fill f y)
  {i j : D.Mode} {x : D.Config i} {z : D.Config j} {a b : A}
local notation "inside" => plug (C := D.Config) (Frame := D.Frame) D.fill

theorem Step.tick {y} (s : D.Step i x y) : D.Tick (fun _ _ _ (_ : Unit) => ()) i x () y () := by
  obtain ⟨_,E,_,_,r,rfl,rfl⟩ := D.step_iff.mp s
  exact .context E r

include invert in
/-- Deterministic roots and exclusion of competing inner steps suffice. Inversion of the
second tick selects the same child, even when the frame itself is not unique. -/
theorem Tick.unique
    (unfinished : ∀ {i x y}, D.Step i x y → pending i x)
    (roots : ∀ {i x y z}, D.root i x y → D.root i x z → y = z)
    (exclude : ∀ {i j x y} (f : D.Frame i j), pending i x → D.root j (D.fill f x) y → False)
    {y w : D.Config i} {c : A} (s : D.Tick record i x a y b) (t : D.Tick record i x a w c) :
    y = w ∧ b = c := by
  induction s generalizing c with
  | root r =>
    cases t with
    | root u => cases roots r u; exact ⟨rfl,rfl⟩
    | under f u => exact (exclude f (unfinished u.step) r).elim
  | under f u ih =>
    obtain ⟨_,v,rfl⟩ := invert f (unfinished u.step) t
    obtain ⟨rfl,rfl⟩ := ih v
    exact ⟨rfl,rfl⟩

include wrap invert

private theorem descend (E : Ctx D.Frame i j) (no : pending i x) :
    pending j (inside E x) ∧ ∀ z, D.Tick record j (inside E x) a z b →
      ∃ y, D.Tick record i x a y b ∧ z = inside E y := by
  induction E with
  | hole => exact ⟨no,fun _ t => ⟨_,t,rfl⟩⟩
  | wrap f _ ih =>
    refine ⟨wrap f ih.1,?_⟩
    intro z t
    obtain ⟨_,s,rfl⟩ := invert f ih.1 t
    obtain ⟨_,u,rfl⟩ := ih.2 _ s
    exact ⟨_,u,rfl⟩

/-- Only proper prefixes must remain unfinished. The segment may finish at its endpoint. -/
theorem Segment.context_iff {n : Nat} (E : Ctx D.Frame i j)
    (no : ∀ l, l < n → ∀ y c, D.Segment record i l x a y c → pending i y) :
    D.Segment record j n (inside E x) a z b ↔
      ∃ y, D.Segment record i n x a y b ∧ z = inside E y := by
  refine ⟨?_,by rintro ⟨_,s,rfl⟩; exact s.context E⟩
  induction n generalizing a x with
  | zero =>
    intro s
    obtain ⟨rfl,rfl⟩ := s.zero
    exact ⟨_,.nil,rfl⟩
  | succ n ih =>
    intro s
    obtain ⟨_,c,t,u⟩ := s.uncons
    obtain ⟨y,v,rfl⟩ := (descend pending wrap invert (a := a) (b := c) E
      (no 0 (Nat.zero_lt_succ _) x a .nil)).2 _ t
    obtain ⟨w,k,eq⟩ := ih (x := y) (a := c)
      (fun l lt _ _ h => no (l+1) (Nat.succ_lt_succ lt) _ _ (.cons v h)) u
    exact ⟨w,.cons v k,eq⟩

end ETS.Dynamics
