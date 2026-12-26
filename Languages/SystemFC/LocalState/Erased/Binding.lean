import Languages.SystemFC.LocalState.Erased.Dynamics

/-! Show that FC simultaneous substitution becomes term substitution after erasure even under
branches with differing counts of type, evidence and term variables. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)

private def Renames : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,γ⟩, x => ∀ {δ} (ρ : V.Ren .tm γ δ),
      raw (V.rename S ρ x) = (raw x).rename (ρ .tm trivial)
  | _, _ => True

private theorem zero_up {m n} (ρ : Fin m → Fin n) : Term.up ρ 0 = ρ := by
  funext i
  cases i using Fin.addCases (n := 0) with
  | left => simp only [Term.up,joinVec,Fin.addCases_left]; rfl
  | right i => nomatch i

local macro "children" ih:ident up:ident : tactic => `(tactic|
  (case' tabs => refine ($ih () ($up ())).trans ?_
   case' tapp | castTm => refine ($ih true ($up true)).trans ?_
   case' cabs => refine congrArg Term.delay (($ih (.inr ()) ($up (.inr ()))).trans ?_)
   case' capp => refine congrArg Term.force (($ih true ($up true)).trans ?_)
   case' getST => refine congrArg Term.get (($ih (.inr ()) ($up (.inr ()))).trans ?_)
   case' app =>
     refine congr (congrArg Term.app (($ih true ($up true)).trans ?_))
       (($ih false ($up false)).trans ?_)
   case' seq =>
     refine congr (congrArg Term.seq (($ih true ($up true)).trans ?_))
       (($ih false ($up false)).trans ?_)
   case' setST =>
     refine congr (congrArg Term.set (($ih (.inr true) ($up (.inr true))).trans ?_))
       (($ih (.inr false) ($up (.inr false))).trans ?_)
   case' run =>
     refine congr (congrArg (Term.run _) (funext fun j =>
       ($ih (.inr (.inl j)) ($up (.inr (.inl j)))).trans ?_))
       (($ih (.inr (.inr ())) ($up (.inr (.inr ())))).trans ?_)))

private theorem renames {i} (t : Tree (S).container i) : Renames t := by
  induction t with
  | @node i a cs ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    intro δ ρ
    rcases a with v | a
    · rfl
    let up := fun p => (V.ren S).lift (((S).children (s := .tm) a).2 p) ρ
    rcases a with a | a | a <;> cases a <;> try rfl
    case lam => exact congrArg Term.lam (ih false (up false))
    case cases ks b c d =>
      refine congr (congrArg (Term.cases ks d) ?_) (funext fun j => ?_)
      · exact (ih (.inl false) (up (.inl false))).trans
          (congrArg (fun g => Term.rename g _) (zero_up _))
      · exact ih (.inr j) (up (.inr j))
    children ih up
    all_goals exact congrArg (fun g => Term.rename g _) (zero_up _)

variable {γ δ : V.Scope .tm}

private def images (σ : V.Sub S .tm γ δ) : Fin (γ .tm trivial) → Term (δ .tm trivial) :=
  fun i => raw (σ .tm trivial i)

private theorem lifted (σ : V.Sub S .tm γ δ) (b c d : Nat) :
    images ((V.sub S).lift (slot .tm b c d) σ) = Term.under (images σ) d := by
  funext i
  change Fin (γ .tm trivial + d) at i
  cases i using Fin.addCases <;>
    dsimp only [images,Visibility.sub,Visibility.scopes,Term.under,joinVec,slot,scope]
  · rename_i j
    erw [Fin.addCases_left,Fin.addCases_left]
    exact renames (σ .tm trivial j) _
  · erw [Fin.addCases_right,Fin.addCases_right]; rfl

private theorem unbound (σ : V.Sub S .tm γ δ) (b c : Nat) :
    images ((V.sub S).lift (slot .tm b c 0) σ) = images σ := by
  rw [lifted]
  funext i
  cases i using Fin.addCases (n := 0) with
  | left =>
    simp only [Term.under,joinVec,Fin.addCases_left]
    exact Term.rename_id _
  | right i => nomatch i

private def Substitutes : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,γ⟩, x => ∀ {δ} (σ : V.Sub S .tm γ δ),
      raw (V.subst S σ x) = (raw x).subst (images σ)
  | _, _ => True

private theorem substitutes {i} (t : Tree (S).container i) : Substitutes t := by
  induction t with
  | @node i a cs ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    intro δ σ
    rcases a with v | a
    · rfl
    let up := fun p => (V.sub S).lift (((S).children (s := .tm) a).2 p) σ
    rcases a with a | a | a <;> cases a <;> try rfl
    case lam =>
      exact congrArg Term.lam ((ih false (up false)).trans
        (congrArg (fun g => Term.subst g _) (lifted σ 0 0 1)))
    case cases ks b c d =>
      refine congr (congrArg (Term.cases ks d) ?_) (funext fun j => ?_)
      · exact (ih (.inl false) (up (.inl false))).trans
          (congrArg (fun g => Term.subst g _) (unbound σ 0 0))
      · exact (ih (.inr j) (up (.inr j))).trans
          (congrArg (fun g => Term.subst g _) (lifted σ (b j) (c j) (d j)))
    children ih up
    all_goals
      first
      | exact congrArg (fun g => Term.subst g _) (unbound σ 0 0)
      | exact congrArg (fun g => Term.subst g _) (unbound σ 1 0)
      | exact congrArg (fun g => Term.subst g _) (unbound σ 0 1)

theorem erase_subst (σ : Fin n → Ty ops p) (τ : Fin u → Co ops p v) (θ : Fin m → Tm ops p v w)
    (e : Tm ops n u m) :
    erase (subst σ τ θ e) = (erase e).subst (fun i => erase (θ i)) := by
  unfold subst
  exact substitutes e _

local notation "P" => (SystemFC.ops ⊕ₛ source)
local notation "extend" => Signature.extendRight ST.Runtime.ops

private theorem extend_rename {s γ δ} (ρ : V.Ren s γ δ) (e : (P).Term s γ) :
    extend (V.rename P ρ e) = V.rename S ρ (extend e) :=
  Signature.Action.extendRight ST.Runtime.ops (V.ren P) (V.ren S) (fun f => f)
    (by intros; exact Signature.extendRight_var ..) (by intros; rfl) ρ e

private def mapSub {s γ δ} (σ : V.Sub P s γ δ) : V.Sub S s γ δ :=
  fun a h i => extend (σ a h i)

private theorem extend_subst {s γ δ} (σ : V.Sub P s γ δ) (e : (P).Term s γ) :
    extend (V.subst P σ e) = V.subst S (mapSub σ) (extend e) := by
  refine Signature.Action.extendRight ST.Runtime.ops (V.sub P) (V.sub S) mapSub
    (by intros; rfl) ?_ σ e
  intro s γ δ q f
  funext a h i
  cases i using Fin.addCases <;>
    simp only [mapSub,Visibility.sub,Visibility.scopes,Fin.addCases_left,Fin.addCases_right]
  · exact extend_rename ..
  · exact Signature.extendRight_var ..

theorem extend_closed_subst (θ : Fin m → Tm source p 0 w) (e : Tm source 0 0 m) :
    extend (subst Fin.elim0 Fin.elim0 θ e) =
      subst Fin.elim0 Fin.elim0 (fun i => extend (θ i)) (extend e) := by
  unfold subst
  erw [extend_subst]
  congr 1
  funext a h i
  cases a <;> first | contradiction | rfl | nomatch i

theorem extend_renameTy (ρ : Fin n → Fin p) (A : Ty source n) :
    extend (renameTy ρ A) = renameTy ρ (extend A) := extend_rename ..

theorem compile_subst (σ : Fin n → Ty source p) (τ : Fin u → Co source p v)
    (θ : Fin m → Tm source p v w) (e : Tm source n u m) :
    compile (subst σ τ θ e) = (compile e).subst (fun i => compile (θ i)) := by
  unfold compile erase subst
  erw [extend_subst]
  exact substitutes (extend e) _

private theorem raw_scope (x : (S).Term .tm γ) (e : γ = δ) :
    HEq (raw (inScope x e)) (raw x) := by cases e; rfl

private theorem compile_scope (x : (P).Term .tm γ) (e : γ = δ) :
    HEq (raw (extend (inScope x e))) (raw (extend x)) := by cases e; rfl

private abbrev child (n u m b c d : Nat) :=
  V.scopes.down (s := .tm) (slot .tm b c d) (scope n u m)

private theorem rescope (n u m b c d : Nat) :
    scope (n+b) (u+c) (m+d) = child n u m b c d := by
  funext a h; cases a <;> first | rfl | contradiction

theorem erase_app (f x : Tm ops n u m) :
    erase (app f x) = .app (erase f) (erase x) :=
  congr (congrArg Term.app (eq_of_heq (raw_scope f (rescope n u m 0 0 0))))
    (eq_of_heq (raw_scope x (rescope n u m 0 0 0)))

theorem compile_app (f x : Tm source n u m) :
    compile (app f x) = .app (compile f) (compile x) :=
  congr (congrArg Term.app (eq_of_heq (compile_scope f (rescope n u m 0 0 0))))
    (eq_of_heq (compile_scope x (rescope n u m 0 0 0)))

theorem compile_tapp (f : Tm source n u m) (A) :
    compile (tapp f A) = compile f :=
  eq_of_heq (compile_scope f (rescope n u m 0 0 0))

theorem compile_tabs (k) (x : Tm source (n+1) u m) :
    compile (tabs k x) = compile x :=
  eq_of_heq (compile_scope x (rescope n u m 1 0 0))

theorem compile_lam (A) (x : Tm source n u (m+1)) :
    compile (lam A x) = .lam (compile x) :=
  congrArg Term.lam (eq_of_heq (compile_scope x (rescope n u m 0 0 1)))

theorem compile_op (p) : compile (ST.op (n := n) (u := u) (m := m) p) = .prim p := rfl
theorem compile_var (i : Fin m) : compile (var (n := n) (u := u) i) = .var i := rfl

theorem erase_tapp (f : Tm ops n u m) (A) : erase (tapp f A) = erase f :=
  eq_of_heq (raw_scope f (rescope n u m 0 0 0))

theorem erase_tabs (k) (x : Tm ops (n+1) u m) : erase (tabs k x) = erase x :=
  eq_of_heq (raw_scope x (rescope n u m 1 0 0))

theorem erase_lam (A) (x : Tm ops n u (m+1)) : erase (lam A x) = .lam (erase x) :=
  congrArg Term.lam (eq_of_heq (raw_scope x (rescope n u m 0 0 1)))

theorem erase_capp (f : Tm ops n u m) (g) : erase (capp f g) = .force (erase f) :=
  congrArg Term.force (eq_of_heq (raw_scope f (rescope n u m 0 0 0)))

theorem erase_cabs (k r A B) (e : Tm ops n (u+1) m) :
    erase (cabs k r A B e) = .delay (erase e) :=
  congrArg Term.delay (eq_of_heq (raw_scope e (rescope n u m 0 1 0)))

theorem erase_cast (x : Tm ops n u m) (g) : erase (castTm x g) = erase x :=
  eq_of_heq (raw_scope x (rescope n u m 0 0 0))

theorem erase_cases (ks : Alternatives z) (b c d : Fin z → Nat) (A) (e : Tm ops n u m)
    (rhs : ∀ i, Tm ops (n+b i) (u+c i) (m+d i)) :
    erase (cases ks b c d A e rhs) = .cases ks d (erase e) (fun i => erase (rhs i)) :=
  congr (congrArg (Term.cases ks d) (eq_of_heq (raw_scope e (rescope n u m 0 0 0))))
    (funext fun i => eq_of_heq (raw_scope (rhs i) (rescope n u m (b i) (c i) (d i))))

open ST.Runtime
theorem erase_op (p) : erase (ST.op (n := n) (u := u) (m := m) p) = .prim p := rfl
theorem erase_var (i : Fin m) : erase (var (n := n) (u := u) i) = .var i := rfl
theorem erase_loc (r i) (A : Ty ops n) : erase (loc (u := u) (m := m) r i A) = .loc (number r) i := rfl

theorem erase_get (s A) (x : Tm ops n u m) : erase (getST s A x) = .get (erase x) :=
  congrArg Term.get (eq_of_heq (raw_scope x (rescope n u m 0 0 0)))

theorem erase_set (s A) (x y : Tm ops n u m) : erase (setST s A x y) = .set (erase x) (erase y) :=
  congr (congrArg Term.set (eq_of_heq (raw_scope x (rescope n u m 0 0 0))))
    (eq_of_heq (raw_scope y (rescope n u m 0 0 0)))

theorem erase_seq (x y : Tm ops n u m) : erase (ST.Runtime.seq x y) = .seq (erase x) (erase y) :=
  congr (congrArg Term.seq (eq_of_heq (raw_scope x (rescope n u m 0 0 0))))
    (eq_of_heq (raw_scope y (rescope n u m 0 0 0)))

theorem erase_run (r k ts) (xs : Fin k → Tm ops n u m) (e : Tm ops n u m) :
    erase (run r k ts xs e) = .run r (fun i => erase (xs i)) (erase e) :=
  congr (congrArg (Term.run r) (funext fun i => eq_of_heq (raw_scope (xs i) (rescope n u m 0 0 0))))
    (eq_of_heq (raw_scope e (rescope n u m 0 0 0)))

private def SameImage (r : Nat) : ∀ {i}, Tree (S).container i → Prop
  | ⟨.tm,_⟩, x => raw (retire r x) = raw x
  | _, _ => True

private theorem retired (r : Nat) {i} (t : Tree (S).container i) : SameImage r t := by
  induction t with
  | @node i a cs ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    rcases a with v | a | a | a <;> try rfl
    all_goals cases a <;> try rfl
    case lam => exact congrArg Term.lam (ih false)
    case tabs => exact ih ()
    case tapp | castTm => exact ih true
    case cabs => exact congrArg Term.delay (ih (.inr ()))
    case capp => exact congrArg Term.force (ih true)
    case app =>
      have h := congr (congrArg Term.app (ih true)) (ih false)
      exact h
    case cases =>
      rename_i _ ks _ _ d
      have h := congr (congrArg (Term.cases ks d) (ih (.inl false)))
        (funext fun i => show raw (retire r (cs (.inr i))) = raw (cs (.inr i)) from ih (.inr i))
      exact h
    case getST => exact congrArg Term.get (ih (.inr ()))
    case setST =>
      have h := congr (congrArg Term.set (ih (.inr true))) (ih (.inr false))
      exact h
    case seq =>
      have h := congr (congrArg Term.seq (ih true)) (ih false)
      exact h
    case run =>
      rename_i s k
      have h := congr (congrArg (Term.run (k := k) s) (funext fun i =>
        show raw (retire r (cs (.inr (.inl i)))) = raw (cs (.inr (.inl i))) from ih (.inr (.inl i))))
        (ih (.inr (.inr ())))
      exact h
    case loc =>
      rename_i s i
      cases s with
      | live j =>
        change Term.loc (m := γ .tm trivial) (number (if j = r then .retired j else .live j)) i =
          .loc j i
        split <;> rfl
      | retired => rfl

theorem erase_retire (r : Nat) (e : Tm ops n u m) : erase (retire r e) = erase e :=
  retired r e

theorem erase_con (k) (ts : Fin p → Ty ops n) (gs : Fin c → Co ops n u)
    (xs : Fin d → Tm ops n u 0) :
    erase (SystemFC.con k ts gs xs) = con k c (fun i => erase (xs i)) := by
  have tys (l : List (Ty ops n)) (x : Tm ops n u 0) :
      erase (l.foldl tapp x) = erase x := by
    induction l generalizing x <;> simp only [List.foldl_nil,List.foldl_cons, *,erase_tapp]
  have cos (l : List (Co ops n u)) (x : Tm ops n u 0) :
      erase (l.foldl capp x) = Nat.repeat Term.force l.length (erase x) := by
    induction l generalizing x with
    | nil => rfl
    | cons g l ih =>
      rw [List.foldl_cons,ih,erase_capp,List.length_cons]
      generalize l.length = a
      induction a with
      | zero => rfl
      | succ _ h => exact congrArg Term.force h
  have args (l : List (Tm ops n u 0)) (x : Tm ops n u 0) :
      erase (l.foldl app x) = (l.map erase).foldl Term.app (erase x) := by
    induction l generalizing x <;>
      simp only [List.foldl_nil,List.foldl_cons,List.map_nil,List.map_cons, *,erase_app]
  unfold SystemFC.con con
  rw [args,cos,tys,List.length_ofFn,List.map_ofFn]
  rfl

end Languages.SystemFC.WithST.Erased
