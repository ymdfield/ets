import ExtensibleTypeSystem.Libraries.Simulation
import Languages.SystemFC.LocalState.Simulation.RegionRelation

/-! One-step simulation preserving the ID correspondence. For a one-sided `runST`, complete that
computation before restoring the correspondence. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding ETS.Fresh Term
variable {W V : Names} {x y a b : Expr}

namespace Rel

private theorem pair (t : Rel W (.app a x) y) (ne : a ≠ .prim .runST) :
    ∃ b c, y = .app b c ∧ Rel W a b ∧ Rel W x c := by
  cases t with
  | app f u => exact ⟨_,_,rfl,f,u⟩
  | skip => contradiction

private theorem args {p} (t : Rel W (.app (.prim p) x) y) (ne : p ≠ .runST) :
    ∃ b, y = .app (.prim p) b ∧ Rel W x b := by
  cases t with
  | app f u => cases f; exact ⟨_,rfl,u⟩
  | skip => contradiction

theorem binary {p} (t : Rel W (.app (.app (.prim p) a) x) y) (ne : p ≠ .runST) :
    ∃ b c, y = .app (.app (.prim p) b) c ∧ Rel W a b ∧ Rel W x c := by
  cases t with
  | app f u =>
    obtain ⟨_,rfl,v⟩ := f.args ne
    exact ⟨_,_,rfl,v,u⟩

private theorem spine_args (xs : Fin d → Expr) (sp : Spine a)
    (t : Rel W ((List.ofFn xs).foldl Term.app a) y) :
    ∃ b, ∃ ys : Fin d → Expr, y = (List.ofFn ys).foldl Term.app b ∧ Rel W a b ∧
      ∀ i, Rel W (xs i) (ys i) := by
  induction d generalizing a with
  | zero => exact ⟨_,Fin.elim0,rfl,t,fun i => nomatch i⟩
  | succ d ih =>
    rw [List.ofFn_succ,List.foldl_cons] at t
    obtain ⟨_,ys,rfl,h,u⟩ := ih _ (.app sp) t
    obtain ⟨_,z,rfl,f,v⟩ := h.pair (by rintro rfl; cases sp with | head e => cases e)
    refine ⟨_,Fin.cases z ys,?_,f,?_⟩
    · simp [List.ofFn_succ]
    · intro i; cases i using Fin.cases <;> simp <;> first | exact v | exact u _

theorem con_args {k c} {xs : Fin d → Expr} (t : Rel W (con k c xs) y) :
    ∃ ys : Fin d → Expr, y = con k c ys ∧ ∀ i, Rel W (xs i) (ys i) := by
  have hd : Head (Nat.repeat Term.force c (.data k)) := by
    clear t
    induction c with
    | zero => exact .data
    | succ _ ih => exact .force ih
  obtain ⟨b,ys,rfl,g,v⟩ := spine_args xs (.head hd) t
  suffices b = Nat.repeat Term.force c (.data k) by exact ⟨ys,by rw [this]; rfl,v⟩
  clear v t
  generalize Nat.repeat Term.force c (.data k) = a at hd g ⊢
  induction hd generalizing b with
  | data => cases g; rfl
  | force h ih => cases g with | force u => rw [ih _ u]

theorem value (t : Rel W x y) (v : Value x) : Value y := by
  cases v
  case data sp =>
    apply Value.data
    induction sp generalizing y with
    | head h =>
      apply Spine.head
      induction h generalizing y with
      | data => cases t; exact .data
      | force _ ih => cases t with | force u => exact .force (ih u)
    | app sp ih =>
      cases t with
      | app f _ => exact .app (ih f)
      | skip => cases sp with | head e => cases e
  case bind =>
    obtain ⟨_,_,rfl,_,_⟩ := t.binary nofun
    exact .bind
  all_goals
    first
    | (obtain ⟨_,rfl,_⟩ := t.args nofun
       first | exact .pure | exact .new | exact .partialBind | exact .partialWrite
             | exact .partialModify | exact .partialStrict | exact .partialEq)
    | (cases t; first | exact .lam | exact .delay | exact .prim | exact .loc | exact .get | exact .set)

end Rel

def supply : ∀ i, Config i → Nat
  | .eval, x | .exec _, x => x.1

def term : ∀ i, Config i → Expr
  | .eval, (_,x) => x
  | .exec r, (_,h,x) => .run r h.2 x

abbrev Follow := MatchStep dyn supply term weight (fun W => Rel W)

def Sim : ∀ i, Config i → Config i → Prop
  | .eval, (n,x), z => ∀ {W m y}, Valid W n m → Rel W x y → Follow W .eval .eval (n,x) z (m,y)
  | .exec r, (n,h,x), z => ∀ {W m s} {g : Fin h.1 → Expr} {y},
      Valid W n m → W r s → (∀ i, Rel W (h.2 i) (g i)) → Rel W x y →
      Follow W (.exec r) (.exec s) (n,h,x) z (m,⟨h.1,g⟩,y)

private theorem Follow.root {i j : Mode} {x z : Config i} {y d : Config j}
    (s : Root j y d) (ok : Valid W (supply i z) (supply j d))
    (t : Rel W (term i z) (term j d)) : Follow W i j x z y :=
  .inl ⟨W,d,fun _ _ h => h,.root s,ok,t⟩

private theorem update_rel (t : Rel W x y) (f : Rel W a b) :
    Rel W (modifyBody (fun _ u => u) x a) (modifyBody (fun _ u => u) y b) ∧
    Rel W (modifyBody Term.seq x a) (modifyBody Term.seq y b) := by
  have v := Rel.app (f.rename (Fin.elim0 : Fin 0 → Fin 1)) (.var (i := 0))
  have w := Rel.app (.app (.prim (p := .writeSTRef)) (t.rename Fin.elim0)) v
  have r := Rel.app (.prim (p := .bind)) (.app (.prim (p := .readSTRef)) t)
  exact ⟨.app r (.lam w),.app r (.lam (.seq v w))⟩

private theorem root_sim {i : Mode} {x z : Config i} (h : Root i x z) : Sim i x z := by
  cases h
  case bindPure =>
    intro W m s g y ok rs heap t
    obtain ⟨_,_,rfl,u,f⟩ := t.binary nofun
    obtain ⟨_,rfl,v⟩ := u.args nofun
    exact .root .bindPure ok (.run rs heap (.app f v))
  case newRef =>
    intro W m s g y ok rs heap t
    obtain ⟨_,rfl,v⟩ := t.args nofun
    refine .root .newRef ok (.run rs ?_ (.app .prim (.loc rs)))
    intro j
    cases j using Fin.lastCases <;> simp only [allocate,snoc_castSucc,snoc_last]
    · exact v
    · exact heap _
  case get r n h i =>
    intro W m s g y ok rs heap t
    cases t with | get u =>
      cases u with | loc a =>
        cases (ok.2 rs a).mp rfl
        exact .root (.get ⟨_,g⟩ i) ok (.run rs heap (.app .prim (heap i)))
  case set r n h x i =>
    intro W m s g y ok rs heap t
    cases t with | set u v =>
      cases u with | loc a =>
        cases (ok.2 rs a).mp rfl
        refine .root (.set ⟨_,g⟩ i) ok (.run rs ?_ (.app .prim (.loc rs)))
        intro j; simp only [update]; split <;> first | exact v | exact heap _
  all_goals intro W m y ok t
  case beta =>
    cases t with | app f u => cases f with | lam v => exact .root .beta ok (v.subst fun _ => u)
  case cBeta =>
    cases t with | force u => cases u with | delay v => exact .root .cBeta ok v
  case iota i c xs =>
    cases t with | cases u v =>
      obtain ⟨ys,rfl,a⟩ := u.con_args
      refine .root (.iota i c ys) ok ((v i).subst ?_)
      intro j
      cases j using Fin.addCases with
      | left l => exact Fin.elim0 l
      | right k => simp only [joinVec,Fin.addCases_right]; exact a _
  case enter n p =>
    cases t with
    | app f u =>
      cases f
      obtain ⟨V,ext,hv,nm⟩ := fresh ok
      exact .inl ⟨V,_,ext,.root Root.enter,hv,.run nm (fun i => nomatch i) (u.mono ext)⟩
    | skip h =>
      rw [lift_zero,lift_zero]
      exact .inr ⟨_,h.2.2 n,h.2.1,⟨fun _ _ a => ⟨Nat.lt_succ_of_lt (ok.1 a).1,
        (ok.1 a).2⟩,ok.2⟩,.refl h.1⟩
  case exit =>
    cases t with | run _ _ v =>
      obtain ⟨_,rfl,u⟩ := v.args nofun
      exact .root .exit ok u
  case read =>
    obtain ⟨_,rfl,u⟩ := t.args nofun
    cases u with | loc a => exact .root .read ok (.get (.loc a))
  case writeRef =>
    obtain ⟨_,_,rfl,u,v⟩ := t.binary nofun
    cases u with | loc a =>
      exact .root .writeRef ok (.app (.app .prim (.set (.loc a) v)) (.lam (.app .prim .data)))
  case modify | modify' =>
    obtain ⟨_,_,rfl,u,v⟩ := t.binary nofun
    first | exact .root .modify ok (update_rel u v).1 | exact .root .modify' ok (update_rel u v).2
  case force val =>
    cases t with | seq u v => exact .root (.force (u.value val)) ok v
  case compare n r i s j =>
    obtain ⟨_,_,rfl,u,v⟩ := t.binary nofun
    cases u with | loc a =>
      cases v with | loc b =>
        refine .root .compare ok ?_
        simp only [term,ok.2 a b]
        exact .data

private theorem supply_fill {i j} (f : Frame i j) (x : Config i) :
    supply j (fill f x) = supply i x := by cases f <;> rfl

private theorem weight_fill {i j} (f : Frame i j) (x z : Config i)
    (lt : weight (term i z) < weight (term i x)) :
    weight (term j (fill f z)) < weight (term j (fill f x)) := by
  cases f <;> rcases x with ⟨_,_⟩ <;> rcases z with ⟨_,_⟩ <;>
    simp only [fill,term,bindM,write,compareRef,weight] at lt ⊢ <;> omega

private theorem Follow.wrap {i j k l} {x z : Config i} {y : Config j}
    (h : Follow W i j x z y) (f : Frame i k) (g : Frame j l)
    (keep : ∀ {V}, Extends W V → ∀ a b, Rel V (term i a) (term j b) →
      Rel V (term k (fill f a)) (term l (fill g b))) :
    Follow W k l (fill f x) (fill f z) (fill g y) :=
  h.under f g (supply_fill f) (supply_fill g) (weight_fill f x) keep

private theorem frame_sim {i j : Mode} {x z : Config i}
    (f : Frame i j) (p : ¬ Ready i x) (ih : Sim i x z) : Sim j (fill f x) (fill f z) := by
  cases f <;> rcases x with ⟨n,x⟩ <;> rcases z with ⟨k,z⟩
  case underRun r =>
    intro W m y ok t
    cases t with
    | @run _ _ _ s _ _ _ g rs hg a =>
      exact (ih ok rs hg a).wrap (.underRun r) (.underRun s) (fun _ _ _ v => v)
  case ordinary r h =>
    intro W m s g y ok rs hg a
    exact (ih ok a).wrap (.ordinary h) (.ordinary ⟨_,g⟩)
      (fun ext _ _ v => .run (ext rs) (fun i => (hg i).mono ext) v)
  case underBind r u =>
    intro W m s g y ok rs hg t
    obtain ⟨_,v,rfl,a,c⟩ := t.binary nofun
    refine (ih ok rs hg a).wrap (.underBind u) (.underBind v) ?_
    rintro V ext ⟨_,⟨_,h⟩,e⟩ ⟨_,⟨_,l⟩,d⟩ rel
    change Rel V (.run _ h e) (.run _ l d) at rel
    cases rel with
    | run w b a => exact .run w b (.app (.app .prim a) (c.mono ext))
  case forceGet r h =>
    intro W m s g y ok rs hg t
    cases t with | get a =>
      exact (ih ok a).wrap (.forceGet h) (.forceGet ⟨_,g⟩)
        (fun ext _ _ v => .run (ext rs) (fun i => (hg i).mono ext) (.get v))
  case forceSet r h u =>
    intro W m s g y ok rs hg t
    cases t with | @set _ _ _ _ v a c =>
      exact (ih ok a).wrap (.forceSet h u) (.forceSet ⟨_,g⟩ v)
        (fun ext _ _ w => .run (ext rs) (fun i => (hg i).mono ext) (.set w (c.mono ext)))
  all_goals intro W m y ok t
  case app u =>
    obtain ⟨_,v,rfl,a,c⟩ := t.pair (by rintro rfl; exact p .prim)
    exact (ih ok a).wrap (.app u) (.app v) (fun ext _ _ w => .app w (c.mono ext))
  case force =>
    cases t with | force a => exact (ih ok a).wrap .force .force (fun _ _ _ w => .force w)
  case cases ks d rhs =>
    cases t with | @cases _ _ _ _ _ _ _ b a c =>
      exact (ih ok a).wrap (.cases ks d rhs) (.cases ks d b)
        (fun ext _ _ w => .cases w (fun i => (c i).mono ext))
  case matchRead =>
    obtain ⟨_,rfl,a⟩ := t.args nofun
    exact (ih ok a).wrap .matchRead .matchRead (fun _ _ _ w => .app .prim w)
  case matchWrite u =>
    obtain ⟨_,v,rfl,a,c⟩ := t.binary nofun
    exact (ih ok a).wrap (.matchWrite u) (.matchWrite v)
      (fun ext _ _ w => .app (.app .prim w) (c.mono ext))
  case eqLeft u =>
    obtain ⟨_,v,rfl,a,c⟩ := t.binary nofun
    exact (ih ok a).wrap (.eqLeft u) (.eqLeft v)
      (fun ext _ _ w => .app (.app .prim w) (c.mono ext))
  case eqRight r i =>
    obtain ⟨_,_,rfl,a,c⟩ := t.binary nofun
    cases a with | loc rs =>
      rename_i s
      exact (ih ok c).wrap (.eqRight r i) (.eqRight s i)
        (fun ext _ _ w => .app (.app .prim (.loc (ext rs))) w)
  case seqFirst u =>
    cases t with | @seq _ _ _ _ v a c =>
      exact (ih ok a).wrap (.seqFirst u) (.seqFirst v)
        (fun ext _ _ w => .seq w (c.mono ext))

theorem simulate {i : dyn.Mode} {x z : dyn.Config i} (s : dyn.Step i x z) : Sim i x z := by
  induction s with
  | root r => exact root_sim r
  | under f s ih => exact frame_sim f (pending s) ih

end Languages.SystemFC.WithST.Erased
