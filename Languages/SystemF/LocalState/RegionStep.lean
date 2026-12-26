import ExtensibleTypeSystem.Libraries.Simulation
import Languages.SystemF.LocalState.RegionRelation

/-! Match steps of ordinary evaluation and ST execution. Run left-only local computations to
completion in one go. Otherwise use the same root rule once on each side. -/
namespace Languages.SystemF.WithST.Region
open ETS ETS.Binding ETS.Fresh ST.Erased
local notation "ap" => Untyped.app
local notation "Step" => WithST.dyn.Step
variable {W V : Names} {x y f a : Expr} {r s i n m : Nat}

namespace Rel
theorem app_cases (h : Rel W (ap f a) y) :
    (∃ g b, y = ap g b ∧ Rel W f g ∧ Rel W a b) ∨
    (f = op .runST ∧ LocalResult a y) := by
  generalize eq : ap f a = e at h
  cases h <;> try cases congrArg Demand.form eq
  case var i => exact Fin.elim0 i
  case app g b =>
    exact .inl ⟨_,_,rfl,g,b⟩
  case skip p z t =>
    change _ ∨ (_ ∧ LocalResult (lift 0 p) (lift 0 z))
    rw [lift_zero,lift_zero]
    exact .inr ⟨rfl,t⟩

theorem args (h : Rel W (ap f a) y) (no : f ≠ op .runST) :
    ∃ g b, y = ap g b ∧ Rel W f g ∧ Rel W a b :=
  h.app_cases.resolve_right fun t => no t.1

theorem prim_eq {p} (h : Rel W (op p) y) : y = op p := by cases h; rfl
theorem fix_eq (h : Rel W Fix.erased y) : y = Fix.erased := by cases h; rfl
theorem get_eq (h : Rel W getST y) : y = getST := by cases h; rfl
theorem set_eq (h : Rel W setST y) : y = setST := by cases h; rfl
theorem location (h : Rel W (ST.Erased.loc r i) y) : ∃ s, W r s ∧ y = ST.Erased.loc s i := by
  cases h with | loc _ t => exact ⟨_,t,rfl⟩

theorem lambda {b} (h : Rel W (Untyped.lam b) y) : ∃ c, y = Untyped.lam c ∧ Rel W b c := by
  generalize eq : Untyped.lam b = e at h
  cases h <;> try cases congrArg Demand.form eq
  case var i => exact Fin.elim0 i
  case lam t =>
    cases congrFun (eq_of_heq (Tree.node.inj eq).2) ()
    exact ⟨_,rfl,t⟩

theorem sequence (h : Rel W (ST.Erased.seq x a) y) :
    ∃ z b, y = ST.Erased.seq z b ∧ Rel W x z ∧ Rel W a b := by
  generalize eq : ST.Erased.seq x a = e at h
  cases h <;> try cases congrArg Demand.form eq
  case var i => exact Fin.elim0 i
  case seq t u =>
    exact ⟨_,_,rfl,t,u⟩

theorem running {h : Heap 0} (t : Rel W (ST.Erased.run r h x) y) :
    ∃ s g z, y = ST.Erased.run s ⟨h.1,g⟩ z ∧ W r s ∧
      (∀ j, Rel W (h.2 j) (g j)) ∧ Rel W x z := by
  generalize eq : ST.Erased.run r h x = e at t
  have inj {t g z} (eq : ST.Erased.run r h x = ST.Erased.run t g z) :
      r = t ∧ h = g ∧ x = z := Demand.Form.run.inj (congrArg Demand.form eq)
  cases t <;> try solve | cases (Tree.node.inj eq).1
  case run _ u v =>
    obtain ⟨rfl,rfl,rfl⟩ := inj eq
    exact ⟨_,_,_,rfl,by assumption,u,v⟩

theorem unary {p} (h : Rel W (ap (op p) a) y) (ne : p ≠ .runST) :
    ∃ b, y = ap (op p) b ∧ Rel W a b := by
  obtain ⟨_,b,rfl,t,u⟩ := h.args (fun e => ne (Demand.Form.prim.inj (congrArg Demand.form e)))
  rw [t.prim_eq]; exact ⟨_,rfl,u⟩

theorem binary {p} (h : Rel W (ap (ap (op p) x) a) y) (ne : p ≠ .runST) :
    ∃ z b, y = ap (ap (op p) z) b ∧ Rel W x z ∧ Rel W a b := by
  obtain ⟨_,b,rfl,t,u⟩ := h.args (by intro e; cases congrArg Demand.form e)
  obtain ⟨z,rfl,v⟩ := t.unary ne
  exact ⟨_,_,rfl,v,u⟩

theorem value (t : Rel W x y) (h : Demand.value x = true) : Demand.value y = true := by
  have v := Demand.value_final (n := 0) h
  cases v with
  | apply s _ =>
    rcases s with ⟨⟨⟨⟩,a⟩,⟨s,eq⟩⟩ | s
    · change (⟨Mode.eval,a⟩ : Sigma Config) = ⟨.eval,0,x⟩ at eq
      cases eq
      rcases s with s | s
      · obtain ⟨b,hb⟩ := s.down
        change x = Untyped.lam b at hb
        subst x; obtain ⟨_,rfl,_⟩ := t.lambda; rfl
      · have hb : x = Fix.erased := s.down
        subst x; rw [t.fix_eq]; rfl
    · rcases s with ⟨_,⟨eq⟩⟩ | h
      · cases eq
      · change PLift (Value x) at h
        cases h.down
        case prim => rw [t.prim_eq]; rfl
        case location => obtain ⟨_,_,rfl⟩ := t.location; rfl
        case get => rw [t.get_eq]; rfl
        case set => rw [t.set_eq]; rfl
        case getV | partialSet =>
          obtain ⟨_,_,rfl,u,_⟩ := t.args (by intro e; cases congrArg Demand.form e)
          first | rw [u.get_eq]; rfl | rw [u.set_eq]; rfl
        case setV =>
          obtain ⟨_,_,rfl,u,_⟩ := t.args (by intro e; cases congrArg Demand.form e)
          obtain ⟨_,_,rfl,v,_⟩ := u.args (by intro e; cases congrArg Demand.form e)
          rw [v.set_eq]; rfl
        all_goals first
          | obtain ⟨_,rfl,_⟩ := t.unary (by intro e; cases e); rfl
          | obtain ⟨_,_,rfl,_,_⟩ := t.binary (by intro e; cases e); rfl

end Rel

def term : ∀ i : Mode, Config i → Expr
  | .eval, (_,e) => e
  | .exec r, (_,h,e) => run r h e
  | .start, .inl e => compile e
  | .start, .inr (_,e) => e

abbrev Follow := MatchStep WithST.dyn supply term weight (fun W => Rel W)

theorem Follow.step {i j : Mode} {x z : Config i} {y d : Config j}
    (s : Step j y d) (ok : Valid W (supply i z) (supply j d))
    (t : Rel W (term i z) (term j d)) : Follow W i j x z y :=
  .inl ⟨W,d,fun _ _ h => h,s,ok,t⟩

def Sim : ∀ i : Mode, Config i → Config i → Prop
  | .start, _, _ => True
  | .eval, (n,x), z => ∀ {W m y}, Valid W n m → Rel W x y →
      Follow W .eval .eval (n,x) z (m,y)
  | .exec r, (n,h,x), z => ∀ {W m s} {g : Fin h.1 → Expr} {y},
      Valid W n m → W r s → (∀ i, Rel W (h.2 i) (g i)) → Rel W x y →
      Follow W (.exec r) (.exec s) (n,h,x) z (m,⟨h.1,g⟩,y)

local macro "distinct" : tactic => `(tactic| (intro e; cases e))
local macro "notRun" : tactic => `(tactic| (intro e; cases congrArg Demand.form e))

private theorem update_rel {u v : Expr} (a : Rel W x y) (b : Rel W u v) :
    Rel W (update (fun _ w => w) x u) (update (fun _ w => w) y v) ∧
    Rel W (update seq x u) (update seq y v) := by
  have f : Rel W (lift 1 u) (lift 1 v) := b.subst (fun j => nomatch j)
  have ref : Rel W (lift 1 x) (lift 1 y) := a.subst (fun j => nomatch j)
  have val := Rel.app f (.var 0)
  have write := Rel.app (.app (.prim .writeSTRef) ref) val
  have read := Rel.app (.prim .bind) (.app (.prim .readSTRef) a)
  exact ⟨.app read (.lam write),.app read (.lam (.seq val write))⟩

private theorem root {i : Mode} {x z : Config i}
    (h : ST.Erased.Root WithST.dyn.Final i x z) : Sim i x z := by
  cases h
  case eraseTypes => trivial
  case unitCase =>
    intro W m y ok t
    obtain ⟨_,b,rfl,u,v⟩ := t.binary (by distinct)
    cases u.prim_eq
    exact .step (d := (m,b)) (.root (.inr (.unitCase _ _))) ok v
  case boolCase n b x y =>
    intro W m e ok t
    obtain ⟨_,z,rfl,u,v⟩ := t.args (by notRun)
    obtain ⟨_,w,rfl,t',l⟩ := u.binary (by distinct)
    cases t'.prim_eq
    refine .step (d := (m,if b then w else z)) (.root (.inr (.boolCase _ b _ _))) ok ?_
    cases b <;> assumption
  case enter n p =>
    intro W m y ok t
    rcases t.app_cases with ⟨_,q,rfl,f,a⟩ | ⟨_,hy,lt,k⟩
    · cases f.prim_eq
      obtain ⟨V,ext,hv,nm⟩ := fresh ok
      exact .inl ⟨V,(m+1,run m Local.empty q),ext,.root (.inr (.enter _ _)),hv,
        .run nm (fun i => nomatch i) (a.mono ext)⟩
    · exact .inr ⟨(n+1,y),k n,lt,⟨fun _ _ h => ⟨Nat.lt_succ_of_lt (ok.1 h).1,
        (ok.1 h).2⟩,ok.2⟩,.refl hy⟩
  case exit =>
    intro W m y ok t
    obtain ⟨s,g,_,rfl,_,_,v⟩ := t.running
    obtain ⟨b,rfl,u⟩ := v.unary (by distinct)
    exact .step (d := (m,b)) (.root (.inr (.exit _ _ _ _))) ok u
  case bindPure n r h x f =>
    intro W m s g y ok rs heap t
    obtain ⟨_,q,rfl,b,v⟩ := t.binary (by distinct)
    obtain ⟨a,rfl,u⟩ := b.unary (by distinct)
    exact .step (d := (m,⟨h.1,g⟩,ap q a)) (.root (.inr (.bindPure _ _ _ _ _))) ok
      (.run rs heap (.app v u))
  case newRef n r h x =>
    intro W m s g y ok rs heap t
    obtain ⟨b,rfl,u⟩ := t.unary (by distinct)
    refine .step (d := (m,⟨h.1+1,snoc g b⟩,ret (loc s h.1)))
      (.root (.inr (.newRef _ _ _ _))) ok (.run rs ?_ (.app (.prim _) (.loc _ rs)))
    intro j
    cases j using Fin.lastCases with
    | cast i => simp only [snoc_castSucc]; exact heap i
    | last => simp only [snoc_last]; exact u
  case read n r i =>
    intro W m y ok t
    obtain ⟨_,rfl,v⟩ := t.unary (by distinct)
    obtain ⟨s,rs,rfl⟩ := v.location
    exact .step (d := (m,getRef (loc s i))) (.root (.inr (.read _ _ _))) ok (.app .get v)
  case write n r i x =>
    intro W m y ok t
    obtain ⟨_,b,rfl,v,u⟩ := t.binary (by distinct)
    obtain ⟨s,rs,rfl⟩ := v.location
    exact .step (d := (m,bindM (setRef (loc s i) b) (Untyped.lam (ap (op .pure) (op .unitVal)))))
      (.root (.inr (.write _ _ _ _))) ok
      (.app (.app (.prim _) (.app (.app .set v) u)) (.lam (.app (.prim _) (.prim _))))
  case get n r h i t =>
    intro W m s g y ok rs heap a
    obtain ⟨_,_,rfl,b,v⟩ := a.args (by notRun)
    cases b.get_eq
    obtain ⟨u,_,rfl⟩ := v.location
    exact .step (d := (m,⟨h.1,g⟩,ret (g i))) (.root (.inr (.get _ _ ⟨h.1,g⟩ i u))) ok
      (.run rs heap (.app (.prim _) (heap i)))
  case set n r h i t x =>
    intro W m s g y ok rs heap a
    obtain ⟨_,z,rfl,b,w⟩ := a.args (by notRun)
    obtain ⟨_,_,rfl,c,v⟩ := b.args (by notRun)
    cases c.set_eq
    obtain ⟨u,_,rfl⟩ := v.location
    refine .step (d := (m,⟨h.1,fun j => if j = i then z else g j⟩,ret (loc u i)))
      (.root (.inr (.set _ _ ⟨h.1,g⟩ i u z))) ok (.run rs ?_ (.app (.prim _) v))
    intro j; split <;> first | exact w | exact heap j
  case modify =>
    intro W m y ok a
    obtain ⟨b,f,rfl,u,v⟩ := a.binary (by distinct)
    exact .step (d := (m,update (fun _ w => w) b f)) (.root (.inr (.modify _ _ _))) ok
      (update_rel u v).1
  case modify' =>
    intro W m y ok a
    obtain ⟨b,f,rfl,u,v⟩ := a.binary (by distinct)
    exact .step (d := (m,update seq b f)) (.root (.inr (.modify' _ _ _))) ok (update_rel u v).2
  case force n x y val =>
    intro W m e ok t
    obtain ⟨_,b,rfl,v,u⟩ := t.sequence
    exact .step (d := (m,b)) (.root (.inr (.force _ _ _
      (Demand.value_final (v.value (Demand.final_value val)))))) ok u
  case compare n r i t j =>
    intro W m y ok a
    obtain ⟨_,_,rfl,b,c⟩ := a.binary (by distinct)
    obtain ⟨s,rs,rfl⟩ := b.location
    obtain ⟨u,tu,rfl⟩ := c.location
    have eq : (r == t) = (s == u) := Bool.eq_iff_iff.mpr (by simp [ok.2 rs tu])
    rw [eq]
    exact .step (d := (m,op (.boolVal (s == u && i == j)))) (.root (.inr (.compare _ _ _ _ _))) ok
      (.prim _)

theorem weight_app {k} (x y : Term k) : weight (ap x y) = weight x + weight y + 1 := rfl
theorem weight_seq {k} (x y : Term k) : weight (seq x y) = weight x + weight y + 1 := rfl
theorem weight_run {k} (r) (h : Heap k) (x : Term k) : weight (run r h x) = weight x + 1 := rfl

private theorem Rel.bindFrame {h g : Heap 0} {u v : Expr}
    (t : Rel W (ST.Erased.run r h x) (ST.Erased.run s g y)) (f : Rel W u v) :
    Rel W (ST.Erased.run r h (bindM x u)) (ST.Erased.run s g (bindM y v)) := by
  obtain ⟨t,k,b,eq,rs,hg,a⟩ := t.running
  have e : s = t ∧ g = ⟨h.1,k⟩ ∧ y = b := Demand.Form.run.inj (congrArg Demand.form eq)
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact .run rs hg (.app (.app (.prim _) a) f)

private theorem wrap_frame {i j : Mode} (f : ST.Erased.Frame i j) (x : Config i) :
    Demand.wrap (i := i) (j := j) (.inr f) x = ST.Erased.fill f x := rfl

local macro "weight_decreases" : tactic => `(tactic|
  (rintro ⟨_,_⟩ lt
   simp only [wrap_frame,ST.Erased.fill,term,caseUnit,caseBool,readSTRef,writeSTRef,
     getRef,setRef,bindM,eqSTRef,weight_run,weight_app,weight_seq] at lt ⊢
   omega))

private theorem frame {i j : Mode} {x z : Config i} (f : ST.Erased.Frame i j)
    (ih : Sim i x z) : Sim j (ST.Erased.fill f x) (ST.Erased.fill f z) := by
  cases f <;> obtain ⟨n,x⟩ := x <;> obtain ⟨k,z⟩ := z
  case executing => trivial
  case underRun r =>
    intro W m y ok t
    obtain ⟨s,g,b,rfl,rs,hg,a⟩ := t.running
    exact (ih ok rs hg a).under (.inr (.underRun r)) (.inr (.underRun s))
      (fun _ => rfl) (fun _ => rfl) (fun _ lt => lt) (fun _ _ _ v => v)
  case ordinary r h =>
    intro W m s g y ok rs hg a
    refine (ih ok a).under (.inr (.ordinary r h)) (.inr (.ordinary s ⟨h.1,g⟩))
      (fun _ => rfl) (fun _ => rfl) (fun _ lt => Nat.succ_lt_succ lt) ?_
    exact fun ext _ _ v => .run (ext rs) (fun i => (hg i).mono ext) v
  case underBind r u =>
    intro W m s g y ok rs hg t
    obtain ⟨b,v,rfl,a,c⟩ := t.binary (by distinct)
    refine (ih ok rs hg a).under (.inr (.underBind r u)) (.inr (.underBind s v))
      (fun _ => rfl) (fun _ => rfl) ?_ (fun ext _ _ h => h.bindFrame (c.mono ext))
    weight_decreases
  case forceGet r h =>
    intro W m s g y ok rs hg t
    obtain ⟨_,b,rfl,p,a⟩ := t.args (by notRun)
    cases p.get_eq
    refine (ih ok a).under (.inr (.forceGet r h)) (.inr (.forceGet s ⟨h.1,g⟩))
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · weight_decreases
    · exact fun ext _ _ v => .run (ext rs) (fun i => (hg i).mono ext) (.app .get v)
  case forceSet r h u =>
    intro W m s g y ok rs hg t
    obtain ⟨_,v,rfl,b,c⟩ := t.args (by notRun)
    obtain ⟨_,_,rfl,p,a⟩ := b.args (by notRun)
    cases p.set_eq
    refine (ih ok a).under (.inr (.forceSet r h u)) (.inr (.forceSet s ⟨h.1,g⟩ v))
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · weight_decreases
    · exact fun ext _ _ w => .run (ext rs) (fun i => (hg i).mono ext) (.app (.app .set w) (c.mono ext))
  all_goals intro W m y ok t
  case matchRead =>
    obtain ⟨_,rfl,a⟩ := t.unary (by distinct)
    refine (ih ok a).under (.inr .matchRead) (.inr .matchRead)
      (fun _ => rfl) (fun _ => rfl) ?_ (fun _ _ _ v => .app (.prim _) v)
    weight_decreases
  case seqFirst u =>
    obtain ⟨_,v,rfl,a,c⟩ := t.sequence
    refine (ih ok a).under (.inr (.seqFirst u)) (.inr (.seqFirst v))
      (fun _ => rfl) (fun _ => rfl) ?_ (fun ext _ _ w => .seq w (c.mono ext))
    weight_decreases
  case boolScrutinee u v =>
    obtain ⟨_,w,rfl,b,c⟩ := t.args (by notRun)
    obtain ⟨_,q,rfl,a,d⟩ := b.binary (by distinct)
    refine (ih ok a).under (.inr (.boolScrutinee u v)) (.inr (.boolScrutinee q w))
      (fun _ => rfl) (fun _ => rfl) ?_
      (fun ext _ _ h => .app (.app (.app (.prim _) h) (d.mono ext)) (c.mono ext))
    weight_decreases
  case eqRight r i =>
    obtain ⟨_,_,rfl,b,a⟩ := t.binary (by distinct)
    obtain ⟨s,rs,rfl⟩ := b.location
    refine (ih ok a).under (.inr (.eqRight r i)) (.inr (.eqRight s i))
      (fun _ => rfl) (fun _ => rfl) ?_ (fun ext _ _ h => .app (.app (.prim _) (b.mono ext)) h)
    weight_decreases
  all_goals
    rename_i u
    obtain ⟨_,v,rfl,a,c⟩ := t.binary (by distinct)
    first
      | refine (ih ok a).under (.inr (.unitScrutinee u)) (.inr (.unitScrutinee v))
          (fun _ => rfl) (fun _ => rfl) ?_ ?_
      | refine (ih ok a).under (.inr (.matchWrite u)) (.inr (.matchWrite v))
          (fun _ => rfl) (fun _ => rfl) ?_ ?_
      | refine (ih ok a).under (.inr (.eqLeft u)) (.inr (.eqLeft v))
          (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · weight_decreases
    · exact fun ext _ _ h => .app (.app (.prim _) h) (c.mono ext)

theorem simulate {i : WithST.dyn.Mode} {x z : WithST.dyn.Config i} (s : Step i x z) :
    Sim i x z := by
  induction s with
  | root r =>
    rcases r with ⟨u | u⟩ | u
    · cases u with
      | beta n b x =>
        intro W m y ok t
        obtain ⟨_,v,rfl,f,a⟩ := t.args (by notRun)
        obtain ⟨c,rfl,h⟩ := f.lambda
        exact .step (Local.beta m c v) ok (h.subst fun _ => a)
    · cases u with
      | unfoldFix n x =>
        intro W m y ok t
        obtain ⟨_,v,rfl,f,a⟩ := t.args (by notRun)
        cases f.fix_eq
        exact .step (d := (m,ap v (ap Fix.erased v)))
          (.root (.inl (.embed (i := ()) (.inr (.unfoldFix m v))))) ok (.app a t)
    · exact root u
  | @under i j x z f s ih =>
    rcases f with ⟨u | u⟩ | u
    · obtain ⟨n,x⟩ := x
      obtain ⟨k,z⟩ := z
      change Expr at u
      intro W m y ok t
      have ne : x ≠ op .runST := by
        intro e; subst x
        exact Demand.halt_of_ready (i := .eval) (x := (n,op .runST)) rfl ⟨_,s⟩
      obtain ⟨_,v,rfl,a,c⟩ := t.args ne
      refine (ih ok a).under (Demand.functionFrame u) (Demand.functionFrame v)
        (fun _ => rfl) (fun _ => rfl) ?_ (fun ext _ _ h => .app h (c.mono ext))
      intro q lt
      change weight (ap q.2 u) < weight (ap x u)
      rw [weight_app,weight_app]
      exact Nat.succ_lt_succ (Nat.add_lt_add_right lt _)
    · cases u
    · exact frame u ih

end Languages.SystemF.WithST.Region
