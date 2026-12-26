import ExtensibleTypeSystem.Libraries.Mode

/-! Extract an evaluation segment from an evaluation context with an unfinished hole, preserving
length and trace. The language must show that each frame preserves unfinishedness and permits
inversion of an outer step. -/
namespace ETS.Dynamics
variable {D : Dynamics} {A : Type} {record : ∀ i, D.Config i → D.Config i → A → A}
  (pending : ∀ i, D.Config i → Prop)
  (wrap : ∀ {i j} (f : D.Frame i j) {x}, pending i x → pending j (D.fill f x))
  (invert : ∀ {i j x a z b} (f : D.Frame i j), pending i x →
    D.Tick record j (D.fill f x) a z b → ∃ y, D.Tick record i x a y b ∧ z = D.fill f y)
  {i j : D.Mode} {x : D.Config i} {z : D.Config j} {a b : A}
local notation "inside" => plug (C := D.Config) (Frame := D.Frame) D.fill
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
