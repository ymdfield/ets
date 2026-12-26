import Languages.SystemFC.LocalState.Erased.Binding

/-! Termination measure for administrative steps. The first component counts term applications;
the second measures cost at incoming weight k. Charge casts according to k and the inner
application count. The function weight covers duplication of casts onto the argument and
application result. Ignore positions not visited by evaluation, including type and evidence
contents, lambda bodies and heaps. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding

abbrev Cost := Nat × (Nat → Nat)
namespace Cost

def leaf : Cost := (0,fun _ => 0)
def unary (x : Cost) : Cost := (x.1, fun k => x.2 (k+1) + 1)
def cast (x : Cost) : Cost := (x.1, fun k => x.2 k + k + x.1 + 1)
def apply (f x : Cost) : Cost :=
  (f.1 + x.1 + 1, fun k => f.2 (k + 2*x.1 + 3) + x.2 0)

def Drops (x y : Cost) := x.1 = y.1 ∧ ∀ k, y.2 k < x.2 k

variable {x y : Cost}
theorem Drops.unary (h : Drops x y) : Drops x.unary y.unary :=
  ⟨h.1,fun k => Nat.succ_lt_succ (h.2 (k+1))⟩

theorem Drops.cast (h : Drops x y) : Drops x.cast y.cast := by
  refine ⟨h.1,fun k => ?_⟩
  simp only [Cost.cast,h.1]
  exact Nat.succ_lt_succ (Nat.add_lt_add_right (Nat.add_lt_add_right (h.2 k) _) _)

theorem Drops.left (h : Drops x y) (z) : Drops (apply x z) (apply y z) :=
  ⟨by simp only [apply,h.1],fun k => Nat.add_lt_add_right (h.2 _) _⟩

theorem Drops.right (h : Drops x y) (z) : Drops (apply z x) (apply z y) := by
  refine ⟨by simp only [apply,h.1],fun k => ?_⟩
  simp only [apply,h.1]
  exact Nat.add_lt_add_left (h.2 0) _

theorem push (f x : Cost) : Drops (apply f.cast x) (apply f x.cast).cast := by
  refine ⟨rfl,fun k => ?_⟩
  simp only [apply,cast]; omega

theorem pushUnary (x : Cost) : Drops x.cast.unary x.unary.cast := by
  refine ⟨rfl,fun k => ?_⟩
  simp only [unary,cast]; omega

theorem merge (x : Cost) : Drops x.cast.cast x.cast := by
  refine ⟨rfl,fun k => ?_⟩
  simp only [cast]; omega

theorem pure (f x : Cost) : Drops (apply f x).cast (apply f x.cast) := by
  refine ⟨rfl,fun k => ?_⟩
  simp only [apply,cast]; omega

end Cost

local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
def cost : ∀ {i}, Tree (S).container i → Cost
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) f => .apply (cost (f true)) (cost (f false))
  | ⟨.tm,_⟩, .node (.inr (.inl (.tabs _))) f => .unary (cost (f ()))
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) f
  | ⟨.tm,_⟩, .node (.inr (.inl .capp)) f => .unary (cost (f true))
  | ⟨.tm,_⟩, .node (.inr (.inl .castTm)) f => .cast (cost (f true))
  | ⟨.tm,_⟩, .node (.inr (.inl (.cases ..))) f => cost (f (.inl false))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .getST))) f => cost (f (.inr ()))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .setST))) f => cost (f (.inr true))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) f => cost (f true)
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) f => cost (f (.inr (.inr ())))
  | _,_ => .leaf
termination_by structural _ x => x

private theorem monotone {i} (t : Tree (S).container i) {k l : Nat} (h : k ≤ l) :
    (cost t).2 k ≤ (cost t).2 l := by
  induction t generalizing k l with
  | @node i a f ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try exact Nat.le_refl _
    rcases a with v | a | a | a <;> try exact Nat.le_refl _
    all_goals cases a <;> try exact Nat.le_refl _
    case app => exact Nat.add_le_add_right (ih true (Nat.add_le_add_right (Nat.add_le_add_right h _) _)) _
    case tabs => exact Nat.succ_le_succ (ih () (Nat.succ_le_succ h))
    case tapp | capp => exact Nat.succ_le_succ (ih true (Nat.succ_le_succ h))
    case castTm => exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.add_le_add (ih true h) h) _)
    case cases => exact ih (.inl false) h
    case seq => exact ih true h
    case getST => exact ih (.inr ()) h
    case setST => exact ih (.inr true) h
    case run => exact ih (.inr (.inr ())) h

private def Invariant : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,γ⟩, t => γ .tm trivial = 0 → ∀ {δ} (σ : V.Sub S .tm γ δ),
    cost (V.subst S σ t) = cost t
  | _,_ => True

private theorem invariant {i} (t : Tree (S).container i) : Invariant t := by
  induction t with
  | @node i a f ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    intro h δ σ
    rcases a with v | a
    · have lt := v.2.isLt
      change _ < γ .tm trivial at lt
      omega
    let up := fun p => (V.sub S).lift (((S).children (s := .tm) a).2 p) σ
    rcases a with a | a | a <;> cases a <;> try rfl
    case app =>
      have e := congr (congrArg Cost.apply (ih true h (up true))) (ih false h (up false))
      exact e
    case tabs => exact congrArg Cost.unary (ih () h (up ()))
    case tapp | capp => exact congrArg Cost.unary (ih true h (up true))
    case castTm => exact congrArg Cost.cast (ih true h (up true))
    case cases => exact ih (.inl false) h (up (.inl false))
    case seq => exact ih true h (up true)
    case getST => exact ih (.inr ()) h (up (.inr ()))
    case setST => exact ih (.inr true) h (up (.inr true))
    case run => exact ih (.inr (.inr ())) h (up (.inr (.inr ())))

theorem cost_beta (v : Tm ops (n+1) u 0) (A : Ty ops n) :
    Cost.Drops (cost v).unary.unary (cost (subst (snoc tvar A) cvar var v)) := by
  have e : cost (subst (snoc tvar A) cvar var v) = cost v := invariant v rfl _
  rw [e]
  refine ⟨rfl,fun k => ?_⟩
  have a := monotone v (k := k) (l := k+1+1) (by omega)
  simp only [Cost.unary]; omega

private theorem cost_scope {γ δ : V.Scope .tm} (x : (S).Term .tm γ) (p : γ = δ) :
    cost (inScope x p) = cost x := by cases p; rfl

private theorem child (x : Tm ops (n+b) u m) :
    cost (inScope x (δ := V.scopes.down (s := .tm) (slot .tm b 0 0) (scope n u m))) =
      cost x := cost_scope ..

variable {x y : Tm ops n u m}
theorem cost_app : cost (app x y) = .apply (cost x) (cost y) := by
  have e := congr (congrArg Cost.apply (child (b := 0) x)) (child (b := 0) y)
  exact e
theorem cost_tapp (a) : cost (tapp x a) = (cost x).unary :=
  congrArg Cost.unary (child (b := 0) x)
theorem cost_capp (a) : cost (capp x a) = (cost x).unary :=
  congrArg Cost.unary (child (b := 0) x)
theorem cost_cast (a) : cost (castTm x a) = (cost x).cast :=
  congrArg Cost.cast (child (b := 0) x)
theorem cost_tabs (k) (t : Tm ops (n+1) u m) : cost (tabs k t) = (cost t).unary :=
  congrArg Cost.unary (child (b := 1) t)
theorem cost_cases (ks : Alternatives z) (b c d A rhs) :
    cost (cases ks b c d A x rhs) = cost x := child (b := 0) x
theorem cost_get (s a) : cost (ST.Runtime.getST s a x) = cost x := child (b := 0) x
theorem cost_set (s a) : cost (ST.Runtime.setST s a x y) = cost x := child (b := 0) x
theorem cost_seq : cost (ST.Runtime.seq x y) = cost x := child (b := 0) x
theorem cost_run (r) (z : ST.State ops n u m) :
    cost (ST.closeRun r z) = cost z.2 := child (b := 0) z.2
theorem cost_op (p) : cost (ST.op (n := n) (u := u) (m := m) p) = .leaf := rfl

private theorem cost_con (k) (ts : Fin p → Ty ops n) (gs : Fin c → Co ops n u)
    (xs : Fin d → Tm ops n u m) :
    cost (SystemFC.con k ts gs xs) =
      (List.ofFn xs).foldl (fun f x => Cost.apply f (cost x))
        (Nat.repeat Cost.unary c (Nat.repeat Cost.unary p .leaf)) := by
  have step {α : Type} (l : List α) (op : Tm ops n u m → α → Tm ops n u m)
      (h : ∀ x a, cost (op x a) = (cost x).unary) (f) :
      cost (l.foldl op f) = Nat.repeat Cost.unary l.length (cost f) := by
    induction l generalizing f with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons,ih,h,List.length_cons]
      generalize l.length = b
      induction b with
      | zero => rfl
      | succ _ e => exact congrArg Cost.unary e
  have args (l : List (Tm ops n u m)) (f) :
      cost (l.foldl app f) = l.foldl (fun g x => Cost.apply g (cost x)) (cost f) := by
    induction l generalizing f <;> simp only [List.foldl_nil,List.foldl_cons, *,cost_app]
  unfold SystemFC.con
  rw [args,step _ capp (fun _ => cost_capp),step _ tapp (fun _ => cost_tapp),
    List.length_ofFn,List.length_ofFn]
  rfl

/-- The total cost of casts moved to constructor arguments is strictly less than the outer cast's
cost. -/
theorem cost_fields (k) (ts us : Fin p → Ty ops n) (gs hs : Fin c → Co ops n u)
    (xs ys : Fin d → Tm ops n u m) (eq : ∀ i, ∃ γ, ys i = castTm (xs i) γ) :
    Cost.Drops (cost (SystemFC.con k ts gs xs)).cast (cost (SystemFC.con k us hs ys)) := by
  rw [cost_con,cost_con]
  let fold := fun (a : Cost) (i : Fin d) => Cost.apply a (cost (xs i))
  let fold' := fun (a : Cost) (i : Fin d) => Cost.apply a (cost (ys i))
  have same (l : List (Fin d)) (a b : Cost) (sz : a.1 = b.1)
      (h : ∀ k, b.2 k ≤ a.2 k + a.1) :
      (l.foldl fold a).1 = (l.foldl fold' b).1 ∧
      ∀ k, (l.foldl fold' b).2 k ≤ (l.foldl fold a).2 k + (l.foldl fold a).1 := by
    induction l generalizing a b with
    | nil => exact ⟨sz,h⟩
    | cons i l ih =>
      obtain ⟨γ,e⟩ := eq i
      apply ih
      · simp only [fold,fold',Cost.apply,e,cost_cast,Cost.cast,sz]
      · intro k
        have p := h (k + 2*(cost (xs i)).1 + 3)
        simp only [fold,fold',Cost.apply,e,cost_cast,Cost.cast]; omega
  have vec (f : Fin d → Tm ops n u m) : List.ofFn f = (List.ofFn id).map f := by
    rw [List.map_ofFn]; rfl
  rw [vec xs,vec ys,List.foldl_map,List.foldl_map]
  let a := Nat.repeat Cost.unary c (Nat.repeat Cost.unary p .leaf)
  obtain ⟨sz,h⟩ := same (List.ofFn id) a a rfl (fun _ => Nat.le_add_right ..)
  refine ⟨sz,fun k => ?_⟩
  exact Nat.lt_succ_of_le (Nat.le_trans (h k) (Nat.add_le_add_right (Nat.le_add_right ..) _))

end Languages.SystemFC.WithST.Erased
