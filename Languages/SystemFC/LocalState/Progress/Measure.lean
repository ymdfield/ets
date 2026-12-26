import Languages.SystemFC.LocalState.Progress.ValueHead

/-! Paper proof §7.2. Count only subtrees visited by ordinary evaluation and execution. For `bind`
and reference operations the first argument inside the partial application is also a proper
subterm. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Role
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {n z r : Nat} {Γ : Env ops n 0 0} {g : WithPrelude source}
  {w : World ops} {x y : Tm ops n 0 0}

def weight : ∀ {i}, Tree (S).container i → Nat
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) f => weight (f true) + weight (f false) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl (.tabs _))) f => weight (f ()) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) f
  | ⟨.tm,_⟩, .node (.inr (.inl .capp)) f
  | ⟨.tm,_⟩, .node (.inr (.inl .castTm)) f
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) f => weight (f true) + 1
  | ⟨.tm,_⟩, .node (.inr (.inl (.cases ..))) f => weight (f (.inl false)) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .getST))) f => weight (f (.inr ())) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .setST))) f => weight (f (.inr true)) + 1
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run ..)))) f => weight (f (.inr (.inr ()))) + 1
  | _,_ => 0
termination_by structural _ x => x

private theorem scopeWeight {γ δ : V.Scope .tm} (x : (S).Term .tm γ) (p : γ = δ) :
    weight (inScope x p) = weight x := by cases p; rfl

private theorem child {b} (x : Tm ops (n+b) 0 0) :
    weight (inScope x (δ := V.scopes.down (s := .tm) (slot .tm b 0 0) (scope n 0 0))) =
      weight x := scopeWeight ..

theorem weightApp : weight (app x y) = weight x + weight y + 1 :=
  congrArg Nat.succ (congr (congrArg Nat.add (child (b := 0) x)) (child (b := 0) y))
theorem weightTapp (a) : weight (tapp x a) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightCapp (a) : weight (capp x a) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightCast (a) : weight (castTm x a) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightTabs (k) (t : Tm ops (n+1) 0 0) :
    weight (tabs k t) = weight t + 1 := congrArg Nat.succ (child (b := 1) t)
theorem weightCases (ks : Alternatives z) (b c d A rhs) :
    weight (cases ks b c d A x rhs) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightGet (s A) : weight (getST s A x) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightSet (s A) : weight (setST s A x y) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightSeq : weight (Runtime.seq x y) = weight x + 1 := congrArg Nat.succ (child (b := 0) x)
theorem weightRun (r) (t : State ops n 0 0) :
    weight (closeRun r t) = weight t.2 + 1 := congrArg Nat.succ (child (b := 0) t.2)

def Moves (g : WithPrelude source) (w : World ops) (i : ST.Mode ops) (x : ST.Config ops i) :=
  ∃ y, (WithST g).dyn.Step i (w,x) y

def Evaluates (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) (x : Tm ops n 0 0) :=
  Val Γ x ∨ (∃ t q, x = castTm t q ∧ Val Γ t) ∨ Moves g w (eval n 0 0 Γ) x

def Executes (g : WithPrelude source) (w : World ops) (Γ : Env ops n 0 0) (r : Nat)
    (h : Heap ops n 0 0) (x : Tm ops n 0 0) (s A : Ty ops n) :=
  (∃ t, x = ret s A t) ∨ Moves g w (exec n 0 0 Γ r) (h,x)

def Smaller (g : WithPrelude source) (w : World ops) (l : Nat) :=
  (∀ {n} {Γ : Env ops n 0 0} {e T}, weight e < l → unused Γ w.length → present w e →
    Holds g (.has Γ e T) → Evaluates g w Γ e) ∧
  (∀ {n} {Γ : Env ops n 0 0} {r} {h : Heap ops n 0 0} {e s A q},
    weight e < l → unused (extendStore Γ r h.2.1) w.length → present w e →
    HeapTyped g Γ r h → Holds g (.has (extendStore Γ r h.2.1) e (st s A)) →
    Holds g (.coEq (extendStore Γ r h.2.1) q N (region (.live r)) s) → plain w n q →
    Executes g w Γ r h e s A)

theorem Moves.under {i j} (f : Frames g i j) {x : ST.Config ops i} (a : Moves g w i x) :
    Moves g w j (act g f x) := by
  obtain ⟨_,s⟩ := a
  exact ⟨_,.under f s⟩

theorem stMoves {i} {x y : ST.Config ops i}
    (a : ST.Root (Holds g) (fun i t => Derives finals ⟨i,t⟩) i x y) :
    Moves g w i x := ⟨(World.afterRoot w i x,y),.root (.inl ⟨rfl,.inr (.inl a)⟩)⟩

theorem fcMoves (a : SystemFC.Root (globals g) (Holds g)
    (fun i t => Derives finals ⟨.inl i,t⟩) (.eval n 0 0 Γ) x y) :
    Evaluates g w Γ x :=
  .inr (.inr ⟨(World.afterEval w Γ x,y),.root (.inl ⟨rfl,.inl ⟨.inl a⟩⟩)⟩)

end Languages.SystemFC.WithST
