import Languages.SystemFC.Composition

/-! Extend FC erasure from Appendix H to ST machine configurations. Evidence disappears, but
`delay` and `force` preserve when an evidence abstraction's body is demanded. Locations retain
region ID and address. Region exit never reuses IDs. -/
namespace Languages.SystemFC.WithST.Erased
open ETS ETS.Binding

inductive Term : Nat → Type where
  | var : Fin m → Term m
  | lam : Term (m+1) → Term m
  | delay : Term m → Term m
  | app : Term m → Term m → Term m
  | force : Term m → Term m
  | data : Symbol .constructor → Term m
  | cases (ks : Alternatives z) (d : Fin z → Nat) :
      Term m → (∀ i, Term (m+d i)) → Term m
  | prim : ST.Prim → Term m
  | loc (r i : Nat) : Term m
  | get : Term m → Term m
  | set : Term m → Term m → Term m
  | seq : Term m → Term m → Term m
  | run (r : Nat) {k : Nat} : (Fin k → Term m) → Term m → Term m

abbrev Expr := Term 0
abbrev Heap := Σ k, Fin k → Expr

private abbrev trees := (SystemFC.ops ⊕ₛ WithST.ops).container
private def Target : Sigma V.scopes.Scope → Type
  | ⟨.tm,γ⟩ => Term (γ .tm trivial)
  | _ => Unit

def number : ST.Runtime.Region → Nat
  | .live r | .retired r => r

private def project : ∀ {i}, Tree trees i → Target i
  | ⟨.head,_⟩, _ | ⟨.ty,_⟩, _ | ⟨.co,_⟩, _
  | ⟨.globalDecl,_⟩, _ | ⟨.localDecl,_⟩, _ | ⟨.subject,_⟩, _ => ()
  | ⟨.tm,_⟩, .node (.inl i) _ => Term.var i.2
  | ⟨.tm,_⟩, .node (.inr (.inl .lam)) c => Term.lam (project (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl (.tabs _))) c => let body := project (c ()); body
  | ⟨.tm,_⟩, .node (.inr (.inl (.cabs ..))) c => Term.delay (project (c (.inr ())))
  | ⟨.tm,_⟩, .node (.inr (.inl (.dataCon k))) _ => Term.data k
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => Term.app (project (c true)) (project (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) c => let fn := project (c true); fn
  | ⟨.tm,_⟩, .node (.inr (.inl .capp)) c => Term.force (project (c true))
  | ⟨.tm,_⟩, .node (.inr (.inl .castTm)) c => let term := project (c true); term
  | ⟨.tm,_⟩, .node (.inr (.inl .contra)) _ => Term.data unitCon
  | ⟨.tm,_⟩, .node (.inr (.inl (.cases ks _ _ d))) c =>
      Term.cases ks d (project (c (.inl false))) fun i => project (c (.inr i))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inl (.op p)))) _ => Term.prim p
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.loc r i)))) _ => Term.loc (number r) i
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .getST))) c => Term.get (project (c (.inr ())))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .setST))) c =>
      Term.set (project (c (.inr true))) (project (c (.inr false)))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr .seq))) c => Term.seq (project (c true)) (project (c false))
  | ⟨.tm,_⟩, .node (.inr (.inr (.inr (.run r k)))) c =>
      Term.run r (k := k) (fun i => project (c (.inr (.inl i)))) (project (c (.inr (.inr ()))))
termination_by structural _ t => t

abbrev raw {γ : V.Scope .tm} (x : (SystemFC.ops ⊕ₛ WithST.ops).Term .tm γ) :
    Term (γ .tm trivial) := project x
def erase (x : Tm WithST.ops n u m) : Term m := raw x
def compile (x : Tm source n u m) : Term m :=
  erase (Signature.extendRight ST.Runtime.ops x)

/-- Public terms refer to no issued IDs. -/
inductive Public : Term m → Prop where
  | var : Public (.var i)
  | lam : Public b → Public (.lam b)
  | delay : Public b → Public (.delay b)
  | app : Public f → Public x → Public (.app f x)
  | force : Public x → Public (.force x)
  | data : Public (.data k)
  | cases {ks : Alternatives z} {d : Fin z → Nat} {rhs : ∀ i, Term (m+d i)} :
      Public x → (∀ i, Public (rhs i)) → Public (.cases ks d x rhs)
  | prim : Public (.prim p)

private def PublicImage : ∀ {i}, Tree (SystemFC.ops ⊕ₛ source).container i → Prop
  | ⟨.tm,γ⟩, t => Public (m := γ .tm trivial) (project (Signature.extendRight ST.Runtime.ops t))
  | _, _ => True

private theorem public_image {i} (t : Tree (SystemFC.ops ⊕ₛ source).container i) :
    PublicImage t := by
  induction t with
  | @node i a cs ih =>
    rcases i with ⟨cat,γ⟩
    cases cat <;> try trivial
    rcases a with i | a | a
    · exact .var
    · cases a
      case lam => exact .lam (ih false)
      case tabs => exact ih ()
      case cabs => exact .delay (ih (.inr ()))
      case app => exact .app (ih true) (ih false)
      case tapp | castTm => exact ih true
      case capp => exact .force (ih true)
      case cases => exact .cases (ih (.inl false)) (fun i => ih (.inr i))
      all_goals exact .data
    · cases a; exact .prim

theorem public_compile (t : Tm source n u m) : Public (compile t) := public_image t

namespace Term
def rename (ρ : Fin m → Fin n) : Term m → Term n
  | .var i => .var (ρ i)
  | .lam t => .lam (t.rename (joinVec (Fin.castAdd 1 ∘ ρ) (Fin.natAdd n)))
  | .delay t => .delay (t.rename ρ)
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .force t => .force (t.rename ρ)
  | .data k => .data k
  | .cases ks d t rhs => .cases ks d (t.rename ρ) fun i =>
      (rhs i).rename (joinVec (Fin.castAdd (d i) ∘ ρ) (Fin.natAdd n))
  | .prim p => .prim p
  | .loc r i => .loc r i
  | .get t => .get (t.rename ρ)
  | .set t x => .set (t.rename ρ) (x.rename ρ)
  | .seq t x => .seq (t.rename ρ) (x.rename ρ)
  | .run r h t => .run r (fun i => (h i).rename ρ) (t.rename ρ)

def under (σ : Fin m → Term n) (d : Nat) : Fin (m+d) → Term (n+d) :=
  joinVec (fun i => (σ i).rename (Fin.castAdd d)) (Term.var ∘ Fin.natAdd n)

def subst (σ : Fin m → Term n) : Term m → Term n
  | .var i => σ i
  | .lam t => .lam (t.subst (under σ 1))
  | .delay t => .delay (t.subst σ)
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .force t => .force (t.subst σ)
  | .data k => .data k
  | .cases ks d t rhs => .cases ks d (t.subst σ) fun i => (rhs i).subst (under σ (d i))
  | .prim p => .prim p
  | .loc r i => .loc r i
  | .get t => .get (t.subst σ)
  | .set t x => .set (t.subst σ) (x.subst σ)
  | .seq t x => .seq (t.subst σ) (x.subst σ)
  | .run r h t => .run r (fun i => (h i).subst σ) (t.subst σ)

def up (ρ : Fin m → Fin n) (d : Nat) :=
  joinVec (Fin.castAdd d ∘ ρ) (Fin.natAdd n)

theorem rename_id (x : Term m) : x.rename id = x := by
  have uid (m d : Nat) : up (m := m) id d = id := by
    funext i; cases i using Fin.addCases <;> simp [up,joinVec]
  unfold up at uid
  induction x <;> simp only [rename,id_eq, *]

theorem rename_comp (x : Term m) (ρ : Fin m → Fin n) (τ : Fin n → Fin k) :
    (x.rename ρ).rename τ = x.rename (τ ∘ ρ) := by
  have uc {m n k} (ρ : Fin m → Fin n) (τ : Fin n → Fin k) (d : Nat) :
      up τ d ∘ up ρ d = up (τ ∘ ρ) d := by
    funext i; cases i using Fin.addCases <;> simp [up,joinVec]
  unfold up at uc
  induction x generalizing n k <;> simp only [rename, *,Function.comp_apply]

theorem sub_rename (x : Term m) (ρ : Fin m → Fin n) (σ : Fin n → Term k) :
    (x.rename ρ).subst σ = x.subst (σ ∘ ρ) := by
  have uc {m n k} (ρ : Fin m → Fin n) (σ : Fin n → Term k) (d : Nat) :
      under σ d ∘ up ρ d = under (σ ∘ ρ) d := by
    funext i; cases i using Fin.addCases <;> simp [up,under,joinVec]
  unfold up at uc
  induction x generalizing n k <;> simp only [rename,subst, *,Function.comp_apply]

theorem subst_id (x : Term m) : x.subst Term.var = x := by
  have uid (m d : Nat) : under (m := m) Term.var d = Term.var := by
    funext i; cases i using Fin.addCases <;> simp [under,joinVec,rename]
  induction x <;> simp only [subst, *]

def lift : (m : Nat) → Expr → Term m
  | 0, x => x
  | _+1, x => x.rename Fin.elim0

@[simp] theorem lift_zero (x : Expr) : lift 0 x = x := rfl

theorem lift_eq (m : Nat) (x : Expr) : lift m x = x.rename Fin.elim0 := by
  cases m
  · rw [show (Fin.elim0 : Fin 0 → Fin 0) = id from funext fun i => nomatch i]
    exact (rename_id x).symm
  · rfl

@[simp] theorem rename_lift (x : Expr) (ρ : Fin m → Fin n) :
    (lift m x).rename ρ = lift n x := by
  rw [lift_eq,lift_eq]
  rw [rename_comp, show ρ ∘ Fin.elim0 = Fin.elim0 from funext fun i => nomatch i]

@[simp] theorem subst_lift (x : Expr) (σ : Fin m → Term n) :
    (lift m x).subst σ = lift n x := by
  rw [lift_eq,lift_eq]
  rw [sub_rename]
  conv => rhs; rw [← subst_id (x.rename _),sub_rename]
  exact congrArg (fun f => subst f x) (funext fun i => nomatch i)
end Term
end Languages.SystemFC.WithST.Erased
