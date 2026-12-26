import Languages.SystemFC.Syntax

/-! Appendices A and B. Local contexts preserve the introduction order of all three variable
sorts. Global declarations are partial functions per name sort and stay fixed throughout a
derivation. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role
variable {E : Syntax} {n u m p b c d : Nat}

structure Eqn (E : Syntax) (n : Nat) where
  k : Kind
  r : Role
  lhs : Ty E n
  rhs : Ty E n

def Eqn.ty (q : Eqn E n) := propTy q.k q.r q.lhs q.rhs
def Eqn.map (f : Ty E n → Ty E m) (q : Eqn E n) : Eqn E m :=
  ⟨q.k,q.r,f q.lhs,f q.rhs⟩

inductive Env (E : Syntax) : Nat → Nat → Nat → Type where
  | empty : Env E 0 0 0
  | ty {n u m : Nat} : Env E n u m → Kind → Env E (n+1) u m
  | co {n u m : Nat} : Env E n u m → Eqn E n → Env E n (u+1) m
  | tm {n u m : Nat} : Env E n u m → Ty E n → Env E n u (m+1)
  | localDecl {n u m : Nat} : Env E n u m → LocalDecl E n → Env E n u m

def Env.types : ∀ {n u m}, Env E n u m → Fin n → Kind
  | _,_,_,.empty => Fin.elim0
  | _,_,_,.ty Γ k => snoc Γ.types k
  | _,_,_,.co Γ _ | _,_,_,.tm Γ _ | _,_,_,.localDecl Γ _ => Γ.types

def Env.cos : ∀ {n u m}, Env E n u m → Fin u → Eqn E n
  | _,_,_,.empty => Fin.elim0
  | _,_,_,.ty Γ _ => fun i => (Γ.cos i).map (renameTy Fin.castSucc)
  | _,_,_,.co Γ q => snoc Γ.cos q
  | _,_,_,.tm Γ _ | _,_,_,.localDecl Γ _ => Γ.cos

def Env.terms : ∀ {n u m}, Env E n u m → Fin m → Ty E n
  | _,_,_,.empty => Fin.elim0
  | _,_,_,.ty Γ _ => fun i => renameTy Fin.castSucc (Γ.terms i)
  | _,_,_,.co Γ _ | _,_,_,.localDecl Γ _ => Γ.terms
  | _,_,_,.tm Γ t => snoc Γ.terms t

def Env.localDecls : ∀ {n u m}, Env E n u m → List (LocalDecl E n)
  | _,_,_,.empty => []
  | _,_,_,.ty Γ _ => Γ.localDecls.map (V.rename (ops ⊕ₛ E) (fun
      | .ty,_ => Fin.castSucc
      | .head,h | .co,h | .tm,h | .globalDecl,h | .localDecl,h | .subject,h => nomatch h))
  | _,_,_,.co Γ _ | _,_,_,.tm Γ _ => Γ.localDecls
  | _,_,_,.localDecl Γ d => d :: Γ.localDecls

/-- `∀ā. ∀b̄. φ̄ ⇒ σ̄ → D ā`. Universal variables and the parent name determine the result type. -/
structure KDecl (E : Syntax) (p b c d : Nat) where
  parent : Symbol .dataType
  params : Fin p → Kind
  locals : Fin b → Kind
  eqs : Fin c → Eqn E (p+b)
  fields : Fin d → Ty E (p+b)

def closeAll : ∀ {i}, (Fin i → Kind) → Ty E i → Ty E 0
  | 0, _, t => t
  | i+1, ks, t => closeAll (fun j : Fin i => ks j.castSucc) (all (ks (Fin.last i)) t)

def KDecl.ty (s : KDecl E p b c d) : Ty E 0 :=
  closeAll (joinVec s.params s.locals)
    ((List.ofFn s.eqs).foldr (fun q => bin implies q.ty)
      ((List.ofFn s.fields).foldr fn (tyApps (dataTy s.parent) (fun i : Fin p => tvar (i.castAdd b)))))

abbrev TyConstInfo := Kind × List Role

/-- The declaring extension interprets all its own type constants. Interpret children in the
composed language. -/
class Decl (A E : Syntax) where
  get : (a : A.Op .head) → (∀ i : (A.children a).1, let q := (A.children a).2 i
    (ops ⊕ₛ E).Term q.child (V.scopes.down q (scope 0 0 0))) → TyConstInfo
  newtypeHeads : List (A.Op .head) := []

instance {A B : Syntax} [a : Decl A E] [b : Decl B E] : Decl (A ⊕ₛ B) E where
  get
    | .inl s => a.get s
    | .inr s => b.get s
  newtypeHeads := a.newtypeHeads.map Sum.inl ++ b.newtypeHeads.map Sum.inr
instance : Decl (.empty V.scopes) E where
  get a := nomatch a

/-- Each API chooses keys and closed declaration payloads. Payloads may include nonrecursive
syntax arguments. -/
abbrev Table {K : Type} (Payload : K → Type) := ∀ k, Option (Payload k)

namespace Table
variable {K L : Type} {P : K → Type} {Q : L → Type}

def sum (a : Table P) (b : Table Q) : Table (Sum.elim P Q)
  | .inl i => a i
  | .inr j => b j

def declared (t : Table P) (encode : ∀ k, P k → GlobalDecl E 0) (d : GlobalDecl E 0) : Prop :=
  ∃ k x, t k = some x ∧ encode k x = d
end Table

structure Parameter (E : Syntax) where
  adt : Symbol .dataType → Option (Σ k : Kind, Fin k.arity → Role)
  nt : Symbol .newtype → Option TyConstInfo
  constructors : Symbol .constructor → Option (Σ p b c d, KDecl E p b c d)
  families : ∀ {p}, Symbol (.family p) → Option ((Fin p → Kind) × Kind)
  axioms : ∀ {p}, Symbol (.axiomName p) → Option ((Fin p → Kind) × Eqn E p)

def Parameter.empty : Parameter E :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

def info [Decl E E] (g : Parameter E) : TyConst E → Option TyConstInfo
  | .node (.inl v) _ => nomatch v.1.down
  | .node (.inr (.inr a)) cs => some (Decl.get (A := E) (E := E) a cs)
  | .node (.inr (.inl .arrow)) _ | .node (.inr (.inl .implies)) _ =>
    some (.arr star (.arr star star),[R,R])
  | .node (.inr (.inl (.equality k r))) _ => some (.arr k (.arr k star),[r,r])
  | .node (.inr (.inl (.dataTy i))) _ => (g.adt i).map fun x => (x.1, List.ofFn x.2)
  | .node (.inr (.inl (.newTy i))) _ => g.nt i

def rolesAt [Decl E E] (g : Parameter E) (h : TyConst E) (rs : Fin n → Role) : Prop :=
  ∃ k rest, info g h = some (k,List.ofFn rs ++ rest)

/-- `Co_Nth` applies to neither base nor extension newtypes. An extension may specify only type
constants in its own syntax. -/
def projectable [d : Decl E E] (h : TyConst E) : Prop :=
  d.newtypeHeads.foldr (fun a rest =>
    (∀ cs, h ≠ (ops ⊕ₛ E).node (.inr a) cs) ∧ rest) (∀ j, h ≠ newTy j)

def exhaustive (g : Parameter E) (i : Symbol .dataType) (ks : Alternatives n) : Prop :=
  ∀ j a e f l (s : KDecl E a e f l), g.constructors j = some ⟨a,e,f,l,s⟩ →
    s.parent = i → ∃ x, ks.val x = j

def extendMany {α : Type} {F : Nat → Type}
    (add : ∀ {k}, F k → α → F (k+1)) (init : F n) :
    ∀ {l}, (Fin l → α) → F (n+l)
  | 0, _ => init
  | l+1, as => add (extendMany (F := F) add init (fun i : Fin l => as i.castSucc)) (as (Fin.last l))

def typeContext (ks : Fin p → Kind) : Env E p 0 0 :=
  Nat.zero_add p ▸ extendMany (F := fun i => Env E i 0 0) Env.ty .empty ks

/-- Introduce existential type variables, then add equalities and term variables with the parent
arguments substituted. -/
def branchEnv (Γ : Env E n u m) (s : KDecl E p b c d) (ts : Fin p → Ty E n) :
    Env E (n+b) (u+c) (m+d) :=
  let σ := substTy (joinVec (fun i => renameTy (Fin.castAdd b) (ts i)) (fun j : Fin b => tvar (j.natAdd n)))
  let Δ := extendMany (F := fun i => Env E i u m) Env.ty Γ s.locals
  let Θ := extendMany (F := fun i => Env E (n+b) i m) Env.co Δ (fun i => (s.eqs i).map σ)
  extendMany (F := fun i => Env E (n+b) (u+c) i) Env.tm Θ (fun i => σ (s.fields i))

end Languages.SystemFC
