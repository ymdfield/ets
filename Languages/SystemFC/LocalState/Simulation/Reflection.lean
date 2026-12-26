import Languages.SystemFC.LocalState.Simulation.RegionStep

/-! When the left cannot step, no demanded position contains `skip`. Thus values and reducibility
on the right reflect to the left. This also covers untyped stuck terms. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Fresh Term

def Normal (i : Mode) (x : Config i) := ∀ ⦃z⦄, dyn.Step i x z → False

theorem Normal.inner {i j} (f : Frame i j) {x : Config i} (h : Normal j (fill f x)) :
    Normal i x := fun _ s => h (.under f s)

namespace Normal
variable {W : Names} {x y a b : Expr} {n r i : Nat}
local notation "N" => Normal Mode.eval

theorem noRun (h : N (n,Term.app (.prim .runST) x)) : False := h (.root Root.enter)

private theorem pair (h : N (n,x)) (t : Rel W x (.app a b)) :
    ∃ f u, x = .app f u ∧ Rel W f a ∧ Rel W u b := by
  cases t with
  | app f v => exact ⟨_,_,rfl,f,v⟩
  | skip => exact h.noRun.elim

private theorem fn (h : N (n,Term.app x y)) : N (n,x) := inner (.app y) h

private theorem unary {p} (h : N (n,x)) (t : Rel W x (.app (.prim p) b)) :
    ∃ u, x = .app (.prim p) u ∧ Rel W u b := by
  obtain ⟨_,_,rfl,f,u⟩ := h.pair t
  cases f with
  | prim => exact ⟨_,rfl,u⟩
  | skip => exact h.fn.noRun.elim

private theorem binary {p} (h : N (n,x)) (t : Rel W x (.app (.app (.prim p) a) b)) :
    ∃ u v, x = .app (.app (.prim p) u) v ∧ Rel W u a ∧ Rel W v b := by
  obtain ⟨_,_,rfl,f,u⟩ := h.pair t
  obtain ⟨_,rfl,v⟩ := h.fn.unary f
  exact ⟨_,_,rfl,v,u⟩

private theorem location (h : N (n,x)) (t : Rel W x (.loc r i)) :
    ∃ s, x = .loc s i ∧ W s r := by
  cases t with
  | loc a => exact ⟨_,rfl,a⟩
  | skip => exact h.noRun.elim

theorem value (h : N (n,x)) (t : Rel W x y) (v : Value y) : Value x := by
  cases v
  case data sp =>
    apply Value.data
    induction sp generalizing x with
    | head hd =>
      apply Spine.head
      induction hd generalizing x with
      | data => cases t <;> first | exact .data | exact h.noRun.elim
      | force _ ih =>
        cases t with
        | force u => exact .force (ih (inner .force h) u)
        | skip => exact h.noRun.elim
    | app _ ih =>
      obtain ⟨_,_,rfl,f,_⟩ := h.pair t
      exact .app (ih h.fn f)
  case bind => obtain ⟨_,_,rfl,_,_⟩ := h.binary t; exact .bind
  all_goals
    first
    | (obtain ⟨_,rfl,_⟩ := h.unary t
       first | exact .pure | exact .new | exact .partialBind | exact .partialWrite
             | exact .partialModify | exact .partialStrict | exact .partialEq)
    | (cases t <;> first | exact .lam | exact .delay | exact .prim | exact .loc
                         | exact .get | exact .set | exact h.noRun.elim)

private theorem constructor_args {k c} {ys : Fin d → Expr}
    (h : N (n,x)) (t : Rel W x (con k c ys)) : ∃ xs : Fin d → Expr, x = con k c xs := by
  have fold {d} (ys : Fin d → Expr) (a : Expr) {x} (h : N (n,x))
      (t : Rel W x ((List.ofFn ys).foldl Term.app a)) :
      ∃ f, ∃ xs : Fin d → Expr, x = (List.ofFn xs).foldl Term.app f ∧ N (n,f) ∧ Rel W f a := by
    induction d generalizing a x with
    | zero => exact ⟨_,Fin.elim0,rfl,h,t⟩
    | succ _ ih =>
      rw [List.ofFn_succ,List.foldl_cons] at t
      obtain ⟨_,xs,rfl,g,u⟩ := ih _ _ h t
      obtain ⟨_,v,rfl,f,_⟩ := g.pair u
      exact ⟨_,Fin.cases v xs,by simp [List.ofFn_succ],g.fn,f⟩
  obtain ⟨f,xs,rfl,g,u⟩ := fold ys _ h t
  suffices f = Nat.repeat Term.force c (.data k) by exact ⟨xs,by rw [this]; rfl⟩
  clear h t
  induction c generalizing f with
  | zero => cases u <;> first | rfl | exact g.noRun.elim
  | succ c ih =>
    rw [Nat.repeat.eq_2] at u ⊢
    cases u with
    | force b => rw [ih _ (inner .force (x := (n,_)) g) b]
    | skip => exact g.noRun.elim

private theorem eval {r h} (p : Normal (.exec r) (n,h,x)) : N (n,x) := inner (.ordinary h) p

private def Reflect : ∀ i, Config i → Prop
  | .eval, (m,y) => ∀ {W n x}, Valid W n m → Rel W x y → N (n,x) → False
  | .exec s, (m,h,y) => ∀ {W n r} {g : Fin h.1 → Expr} {x},
      Valid W n m → W r s → Rel W x y → Normal (.exec r) (n,⟨h.1,g⟩,x) → False

private theorem reflectRoot {i} {y z : Config i} (s : Root i y z) : Reflect i y := by
  cases s
  case bindPure =>
    intro W n r g x ok rs t h
    obtain ⟨m,f,rfl,u,_⟩ := h.eval.binary t
    have l := inner (.underBind f) (i := .exec r) (x := (n,⟨_,g⟩,m)) h
    obtain ⟨_,rfl,_⟩ := l.eval.unary u
    exact h (.root Root.bindPure)
  case newRef =>
    intro W n r g x ok rs t h
    obtain ⟨_,rfl,_⟩ := h.eval.unary t
    exact h (.root Root.newRef)
  case get i =>
    intro W n r g x ok rs t h
    cases t with
    | skip => exact h.eval.noRun
    | get a =>
      obtain ⟨_,rfl,q⟩ := location (inner (.forceGet ⟨_,g⟩) h) a
      cases (ok.2 rs q).mpr rfl
      exact h (.root (Root.get ⟨_,g⟩ i))
  case set i =>
    intro W n r g x ok rs t h
    cases t with
    | skip => exact h.eval.noRun
    | @set _ _ _ v _ a _ =>
      obtain ⟨_,rfl,q⟩ := location (inner (.forceSet ⟨_,g⟩ v) (j := .exec r) h) a
      cases (ok.2 rs q).mpr rfl
      exact h (.root (Root.set ⟨_,g⟩ i))
  all_goals intro W n x ok t h
  case beta =>
    obtain ⟨_,_,rfl,f,_⟩ := h.pair t
    cases f <;> first | exact h (.root Root.beta) | exact h.fn.noRun
  case cBeta =>
    cases t with
    | skip => exact h.noRun
    | force a =>
      cases a <;> first | exact h (.root Root.cBeta) | exact noRun (inner .force h)
  case iota ks d _ i c ys =>
    cases t with
    | skip => exact h.noRun
    | @cases _ _ _ _ _ _ rhs _ a _ =>
      obtain ⟨xs,rfl⟩ := constructor_args (inner (.cases ks d rhs) (x := (n,_)) h) a
      exact h (.root (Root.iota i c xs))
  case enter =>
    obtain ⟨_,rfl,_⟩ := h.unary t
    exact h.noRun
  case exit =>
    cases t with
    | skip => exact h.noRun
    | @run _ _ r _ e _ g _ _ _ a =>
      have l := inner (.underRun r) (x := (n,⟨_,g⟩,e)) h
      obtain ⟨_,rfl,_⟩ := l.eval.unary a
      exact h (.root Root.exit)
  case read =>
    obtain ⟨_,rfl,a⟩ := h.unary t
    obtain ⟨_,rfl,_⟩ := location (inner .matchRead h) a
    exact h (.root Root.read)
  case writeRef =>
    obtain ⟨_,v,rfl,a,_⟩ := h.binary t
    obtain ⟨_,rfl,_⟩ := location (inner (.matchWrite v) (x := (n,_)) h) a
    exact h (.root Root.writeRef)
  case modify | modify' =>
    obtain ⟨_,_,rfl,_,_⟩ := h.binary t
    first | exact h (.root Root.modify) | exact h (.root Root.modify')
  case force v =>
    cases t with
    | skip => exact h.noRun
    | @seq _ _ _ b _ a _ => exact h (.root (Root.force (value (inner (.seqFirst b) h) a v)))
  case compare i _ _ =>
    obtain ⟨_,v,rfl,a,b⟩ := h.binary t
    obtain ⟨r,rfl,_⟩ := location (inner (.eqLeft v) (x := (n,_)) h) a
    obtain ⟨_,rfl,_⟩ := location (inner (.eqRight r i) (x := (n,v)) h) b
    exact h (.root Root.compare)

private theorem reflectFrame {i j} {y : Config i} (f : Frame i j) (ih : Reflect i y) :
    Reflect j (fill f y) := by
  cases f <;> rcases y with ⟨m,y⟩
  case ordinary =>
    intro W n r g x ok _ t h
    exact ih ok t h.eval
  case underBind =>
    intro W n r g x ok rs t h
    obtain ⟨_,v,rfl,a,_⟩ := h.eval.binary t
    exact ih ok rs a (inner (.underBind v) (x := (n,⟨_,g⟩,_)) h)
  case forceGet =>
    intro W n r g x ok rs t h
    cases t with
    | skip => exact h.eval.noRun
    | get a => exact ih ok a (inner (.forceGet ⟨_,g⟩) h)
  case forceSet =>
    intro W n r g x ok rs t h
    cases t with
    | skip => exact h.eval.noRun
    | @set _ _ _ v _ a _ => exact ih ok a (inner (.forceSet ⟨_,g⟩ v) h)
  all_goals intro W n x ok t h
  case app =>
    obtain ⟨_,_,rfl,a,_⟩ := h.pair t
    exact ih ok a h.fn
  case force =>
    cases t with
    | skip => exact h.noRun
    | force u => exact ih ok u (inner .force h)
  case cases ks d rhs =>
    cases t with
    | skip => exact h.noRun
    | @cases _ _ _ _ _ _ b _ a _ => exact ih ok a (inner (.cases ks d b) h)
  case underRun =>
    cases t with
    | skip => exact h.noRun
    | @run _ _ r _ e _ g _ rs _ a =>
      exact ih ok rs a (inner (.underRun r) (x := (n,⟨_,g⟩,e)) h)
  case seqFirst =>
    cases t with
    | skip => exact h.noRun
    | @seq _ _ _ b _ a _ => exact ih ok a (inner (.seqFirst b) h)
  case matchRead =>
    obtain ⟨_,rfl,a⟩ := h.unary t
    exact ih ok a (inner .matchRead h)
  case matchWrite =>
    obtain ⟨_,v,rfl,a,_⟩ := h.binary t
    exact ih ok a (inner (.matchWrite v) h)
  case eqLeft =>
    obtain ⟨_,v,rfl,a,_⟩ := h.binary t
    exact ih ok a (inner (.eqLeft v) h)
  case eqRight _ i =>
    obtain ⟨_,v,rfl,a,b⟩ := h.binary t
    obtain ⟨r,rfl,_⟩ := location (inner (.eqLeft v) (x := (n,_)) h) a
    exact ih ok b (inner (.eqRight r i) h)

theorem reflect (h : N (n,x)) (ok : Valid W n m) (t : Rel W x y) : N (m,y) := by
  have blocked {i : dyn.Mode} {a b : dyn.Config i} (s : dyn.Step i a b) : Reflect i a := by
    induction s with
    | root r => exact reflectRoot r
    | under f _ ih => exact reflectFrame f ih
  exact fun _ s => blocked s ok t h

end Normal
end Languages.SystemFC.WithST.Erased
