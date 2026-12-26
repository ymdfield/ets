import Languages.SystemFC.System

/-! Appendix H. Only term variables survive in the erasure target. -/
namespace Languages.SystemFC.Erasure
open ETS ETS.Binding Kind Role

/-- Appendix H. A bullet marks a coercion argument and binds no term variable. -/
inductive Term : Nat → Type where
  | var : Fin m → Term m
  | lam : Term (m+1) → Term m
  | delay : Term m → Term m
  | app : Term m → Term m → Term m
  | force : Term m → Term m
  | data : Symbol .constructor → Term m
  | cases (ks : Alternatives z) (d : Fin z → Nat) :
      Term m → (∀ i, Term (m+d i)) → Term m


private abbrev trees := (ops ⊕ₛ baseSyntax).container
private def Target : Sigma V.scopes.Scope → Type
  | ⟨.tm,γ⟩ => Term (γ .tm trivial)
  | _ => Unit

private def project (unitCtor : Symbol .constructor) :
    ∀ {i}, Tree trees i → Target i
  | ⟨.head,_⟩, _ | ⟨.ty,_⟩, _ | ⟨.co,_⟩, _
  | ⟨.globalDecl,_⟩, _ | ⟨.localDecl,_⟩, _ | ⟨.subject,_⟩, _ => ()
  | ⟨.tm,_⟩, .node (.inl i) _ => Term.var i.2
  | ⟨.tm,_⟩, .node (.inr (.inr s)) _ => nomatch s
  | ⟨.tm,_⟩, .node (.inr (.inl .lam)) c => Term.lam (project unitCtor (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl (.tabs _))) c =>
    let body := project unitCtor (c ())
    body
  | ⟨.tm,_⟩, .node (.inr (.inl (.cabs ..))) c => Term.delay (project unitCtor (c (.inr ())))
  | ⟨.tm,_⟩, .node (.inr (.inl (.dataCon k))) _ => Term.data k
  | ⟨.tm,_⟩, .node (.inr (.inl .app)) c => Term.app (project unitCtor (c true)) (project unitCtor (c false))
  | ⟨.tm,_⟩, .node (.inr (.inl .tapp)) c =>
    let fn := project unitCtor (c true)
    fn
  | ⟨.tm,_⟩, .node (.inr (.inl .capp)) c => Term.force (project unitCtor (c true))
  | ⟨.tm,_⟩, .node (.inr (.inl .castTm)) c =>
    let term := project unitCtor (c true)
    term
  | ⟨.tm,_⟩, .node (.inr (.inl .contra)) _ => Term.data unitCtor
  | ⟨.tm,_⟩, .node (.inr (.inl (.cases ks _ _ d))) c =>
    Term.cases ks d (project unitCtor (c (.inl false))) fun i => project unitCtor (c (.inr i))
termination_by structural _ t => t


/-- The caller supplies the global constructor name for Unit, used by `contra`. -/
def erase (unitCtor : Symbol .constructor) (t : Tm baseSyntax n u m) : Term m :=
  project unitCtor t

def Term.rename (ρ : Fin m → Fin n) : Term m → Term n
  | .var i => .var (ρ i)
  | .lam t => .lam (t.rename (joinVec (Fin.castSucc ∘ ρ) (Fin.natAdd n)))
  | .delay t => .delay (t.rename ρ)
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .force t => .force (t.rename ρ)
  | .data k => .data k
  | .cases ks d t rhs => .cases ks d (t.rename ρ) fun i =>
      (rhs i).rename (joinVec (Fin.castAdd (d i) ∘ ρ) (Fin.natAdd n))

def Term.under (σ : Fin m → Term n) (d : Nat) : Fin (m+d) → Term (n+d) :=
  joinVec (fun i => (σ i).rename (Fin.castAdd d)) (Term.var ∘ Fin.natAdd n)

def Term.subst (σ : Fin m → Term n) : Term m → Term n
  | .var i => σ i
  | .lam t => .lam (t.subst (under σ 1))
  | .delay t => .delay (t.subst σ)
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .force t => .force (t.subst σ)
  | .data k => .data k
  | .cases ks d t rhs => .cases ks d (t.subst σ) fun i => (rhs i).subst (under σ (d i))

def con (k : Symbol .constructor) (bullets : Nat) (xs : Fin d → Term m) : Term m :=
  (List.ofFn xs).foldl Term.app (Nat.repeat Term.force bullets (.data k))

/-- Images of A.1 values under erasure, including the coercion abstraction
    of §4.5.1 and the constructor applications matched by E_Iota. -/
inductive Value : Term m → Prop where
  | lam : Value (.lam t)
  | delay : Value (.delay t)
  | data {c : Nat} (xs : Fin d → Term m) : Value (con k c xs)

inductive Step : Term m → Term m → Prop where
  | beta : Step (.app (.lam t) x) (t.subst (snoc Term.var x))
  | cBeta : Step (.force (.delay t)) t
  | iota {ks : Alternatives z} {d : Fin z → Nat} {rhs : ∀ i, Term (m+d i)}
      (i : Fin z) (c : Nat) (xs : Fin (d i) → Term m) :
      Step (.cases ks d (con (ks.val i) c xs) rhs) ((rhs i).subst (joinVec Term.var xs))
  | app : Step f g → Step (.app f x) (.app g x)
  | cApp : Step t s → Step (.force t) (.force s)
  | cases : Step t s → Step (.cases ks d t rhs) (.cases ks d s rhs)

end Languages.SystemFC.Erasure
