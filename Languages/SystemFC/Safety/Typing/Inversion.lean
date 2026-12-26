import Languages.SystemFC.System

/-! Invert the last rule of a base derivation. Equalities transporting child scopes are not part
of syntax, so return to original scopes when comparing children. -/
namespace Languages.SystemFC.Base
open ETS ETS.Binding Judgment Kind Role

variable {E : Syntax} {n u m : Nat}

theorem unScope {s : Cat} {σ δ : V.Scope s} {a b : (ops ⊕ₛ E).Term s σ}
    {p : σ = δ} (e : inScope a p = inScope b p) : a = b := by
  cases p; exact e

theorem appInj {a b c d : Ty E n} (eq : tyapp a b = tyapp c d) :
    a = c ∧ b = d := by
  have cs := eq_of_heq (Tree.node.inj eq).2
  exact ⟨unScope (congrFun cs true), unScope (congrFun cs false)⟩

theorem constInj {h j : TyConst E}
    (eq : (constant h : Ty E n) = constant j) : h = j :=
  unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) ())

theorem binInj {h j : TyConst E} {a b c d : Ty E n}
    (eq : bin h a b = bin j c d) : h = j ∧ a = c ∧ b = d := by
  obtain ⟨l,r⟩ := appInj eq
  obtain ⟨s,t⟩ := appInj l
  exact ⟨constInj s,t,r⟩

theorem allInj {k l : Kind} {a b : Ty E (n+1)}
    (eq : all k a = all l b) : k = l ∧ a = b := by
  cases (Tree.node.inj eq).1
  exact ⟨rfl, unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) ())⟩

section
variable [Decl E E]

/-- Possible conclusions of extension rules. Invert FC rules for FC outer syntax even when
children use extension syntax. -/
def Foreign : Judgment E → Prop
  | .valid (.localDecl ..) | .extra .. => True
  | .kind _ a _ => Tree.isExtra a
  | .coEq _ γ _ _ _ => Tree.isExtra γ
  | .has _ e _ => Tree.isExtra e
  | _ => False

/-- Static rule composition requires inclusion of FC rules and restrictions on extension
conclusions. Rule set D determines the declaration table, and premises recovered by inversion
are also derivations in D. -/
class CoreRules (D : IC (Judgment E)) (g : outParam (Parameter E)) : Prop where
  intro : ∀ {j}, IC.Last D (IC.collect (typing (env := g))) j → Derives D j
  invert : ∀ {j}, Derives D j → ¬ Foreign j → IC.Last D (IC.collect (typing (env := g))) j

instance {g : Parameter baseSyntax} : CoreRules (Base g).staticRules g where
  intro := fun ⟨s,ps⟩ => .apply (.inl s) ps
  invert := by
    rintro j ⟨s|z,ps⟩ _
    · exact ⟨s,ps⟩
    · nomatch z

variable {δ : IC (Judgment E)} {g : Parameter E} [CoreRules δ g] {Γ : Env E n u m}
  {e x : Tm E n u m} {A B : Ty E n} {γ : Co E n u}
include g

local macro "invertTerm " t:term " at " h:ident " with " eq:ident ppSpace ps:ident : tactic =>
  `(tactic| (
    replace $h := CoreRules.invert $h (fun bad => bad)
    generalize $eq : $t = term at *
    obtain ⟨⟨r,s⟩,$ps:ident⟩ := $h
    cases r <;> rcases s with ⟨e⟩ <;> cases e <;> try cases ($eq)))

local macro "binaryChildren " eq:ident : tactic =>
  `(tactic| (
    have cs := eq_of_heq (Tree.node.inj $eq).2
    cases unScope (congrFun cs true)
    cases unScope (congrFun cs false)))

theorem appInv (h : Derives δ (.has Γ (app e x) B)) :
    ∃ A, Derives δ (.has Γ e (fn A B)) ∧ Derives δ (.has Γ x A) := by
  invertTerm (app e x) at h with eq ps
  binaryChildren eq
  exact ⟨_,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem lamInv {b : Tm E n u (m+1)} (h : Derives δ (.has Γ (lam A b) B)) :
    ∃ C, B = fn A C ∧ Derives δ (.has (.tm Γ A) b C) := by
  invertTerm (lam A b) at h with eq ps
  binaryChildren eq
  exact ⟨_,rfl,ps (0 : Fin 1)⟩

theorem tappInv (h : Derives δ (.has Γ (tapp e A) B)) :
    ∃ k C, B = substTy (snoc tvar A) C ∧ Derives δ (.has Γ e (all k C)) ∧
      Derives δ (.kind Γ A k) := by
  invertTerm (tapp e A) at h with eq ps
  binaryChildren eq
  exact ⟨_,_,rfl,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem tabsInv {k} {b : Tm E (n+1) u m} (h : Derives δ (.has Γ (tabs k b) B)) :
    ∃ C, B = all k C ∧ Derives δ (.has (.ty Γ k) b C) := by
  invertTerm (tabs k b) at h with eq ps
  cases (Tree.node.inj eq).1
  cases unScope (congrFun (eq_of_heq (Tree.node.inj eq).2) ())
  exact ⟨_,rfl,ps (0 : Fin 1)⟩

theorem cappInv (h : Derives δ (.has Γ (capp e γ) B)) :
    ∃ k r C D, Derives δ (.has Γ e (bin implies (propTy k r C D) B)) ∧
      Derives δ (.coEq Γ γ r C D) := by
  invertTerm (capp e γ) at h with eq ps
  binaryChildren eq
  exact ⟨_,_,_,_,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem cabsInv {k r C D} {b : Tm E n (u+1) m}
    (h : Derives δ (.has Γ (cabs k r C D b) B)) :
    ∃ T, B = bin implies (propTy k r C D) T ∧ Derives δ (.has (.co Γ ⟨k,r,C,D⟩) b T) := by
  invertTerm (cabs k r C D b) at h with eq ps
  cases (Tree.node.inj eq).1
  have cs := eq_of_heq (Tree.node.inj eq).2
  cases unScope (congrFun cs (.inl true))
  cases unScope (congrFun cs (.inl false))
  cases unScope (congrFun cs (.inr ()))
  exact ⟨_,rfl,ps (0 : Fin 1)⟩

theorem castInv (h : Derives δ (.has Γ (castTm e γ) B)) :
    ∃ C, Derives δ (.has Γ e C) ∧ Derives δ (.coEq Γ γ R C B) := by
  invertTerm (castTm e γ) at h with eq ps
  binaryChildren eq
  exact ⟨_,ps (0 : Fin 2),ps (1 : Fin 2)⟩

theorem casesInv {z} {ks : Alternatives z} {b c d : Fin z → Nat}
    {rhs : ∀ i, Tm E (n+b i) (u+c i) (m+d i)}
    (h : Derives δ (.has Γ (cases ks b c d A e rhs) B)) :
    B = A ∧ Derives δ (.kind Γ A star) ∧ ∃ p a, ∃ (ts : Fin p → Ty E n)
      (ds : ∀ i, KDecl E p (b i) (c i) (d i)),
      exhaustive g a ks ∧ Derives δ (.has Γ e (tyApps (dataTy a) ts)) ∧
      ∀ i, (ds i).parent = a ∧ g.constructors (ks.val i) = some ⟨p,b i,c i,d i,ds i⟩ ∧
        Derives δ (.has (branchEnv Γ (ds i) ts) (rhs i) (renameTy (Fin.castAdd (b i)) A)) := by
  invertTerm (cases ks b c d A e rhs) at h with eq ps
  cases (Tree.node.inj eq).1
  have cs := eq_of_heq (Tree.node.inj eq).2
  cases unScope (congrFun cs (.inl true))
  cases unScope (congrFun cs (.inl false))
  rename_i p a ts ds rhs' side
  have same : rhs = rhs' := funext fun i => unScope (congrFun cs (.inr i))
  cases same
  exact ⟨rfl,ps (.inl (1 : Fin 2)),p,a,ts,ds,side.1,ps (.inl (0 : Fin 2)),
    fun i => ⟨(side.2 i).1,(side.2 i).2,ps (.inr i)⟩⟩

end
end Languages.SystemFC.Base
