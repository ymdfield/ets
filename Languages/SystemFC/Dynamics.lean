import Languages.SystemFC.Lifting

/-! Appendices A.1 and A.3. Final forms are values alone for `val`, values and their casts for
`eval`. `top` observes evaluation in the empty context. ETS closes under congruence rules. -/
namespace Languages.SystemFC
open ETS ETS.Binding Kind Role

inductive Mode (E : Syntax) where
  | top
  | eval (n u m : Nat) (Γ : Env E n u m)
  | val (n u m : Nat) (Γ : Env E n u m)
open Judgment Mode
abbrev Config (E : Syntax) : Mode E → Type := fun i =>
  match i with
  | .top => Tm E 0 0 0
  | .eval n u m _ => Tm E n u m
  | .val n u m _ => Tm E n u m
abbrev Spec (E : Syntax) : Mode E → Type := fun i =>
  match i with
  | .top => Ty E 0
  | .eval n _ _ _ => Ty E n
  | .val n _ _ _ => Ty E n
def typingJudgment (E : Syntax) :
    ∀ i : Mode E, (Config E) i → Spec E i → Judgment E := fun i =>
  match i with
  | .top => fun e A => has Env.empty e A
  | .eval _ _ _ Γ => fun e A => has Γ e A
  | .val _ _ _ Γ => fun e A => has Γ e A

variable {E : Syntax}

inductive FinalRule (E : Syntax) where
  | finished (v : Config E Mode.top)
  | vLam (n u m : Nat) (Γ : Env E n u m) (A : Ty E n) (x : Tm E n u (m + 1))
  | vCo (n u m : Nat) (k : Kind) (r : Role) (Γ : Env E n u m) (A B : Ty E n) (x : Tm E n (u + 1) m)
  | vCon (a c d : Nat) (n u m : Nat) (ts : Fin a → Ty E n) (gs : Fin c → Co E n u) (xs : Fin d → Tm E n u m)
    (Γ : Env E n u m) (i : Symbol Space.constructor)
  | vAll (n u m : Nat) (k : Kind) (Γ : Env E n u m) (v : Tm E (n + 1) u m)
  | done (n u m : Nat) (Γ : Env E n u m) (v : Config E (Mode.eval n u m Γ))
  | castDone (n u m : Nat) (Γ : Env E n u m) (v : Tm E n u m) (g : Co E n u)

def finalRules : FinalRule E → IC (Sigma (Config E))
  | .finished v => [⟨eval 0 0 0 .empty,v⟩] ─── ⟨top,v⟩
  | .vLam n u m Γ A x => [] ─── ⟨val n u m Γ,lam A x⟩
  | .vCo n u m k r Γ A B x => [] ─── ⟨val n u m Γ,cabs k r A B x⟩
  | .vCon _ _ _ n u m ts gs xs Γ i => [] ─── ⟨val n u m Γ,con i ts gs xs⟩
  | .vAll n u m k Γ v => [⟨val (n+1) u m (.ty Γ k),v⟩] ─── ⟨val n u m Γ,tabs k v⟩
  | .done n u m Γ v => [⟨val n u m Γ,v⟩] ─── ⟨eval n u m Γ,v⟩
  | .castDone n u m Γ v g => [⟨val n u m Γ,v⟩] ─── ⟨eval n u m Γ,castTm v g⟩

inductive Frame (E : Syntax) : Mode E → Mode E → Type where
  | observe : Frame E (eval 0 0 0 Env.empty) top
  | sTAbsCong (n u m : Nat) (k : Kind) (Γ : Env E n u m) :
    Frame E (eval (n + 1) u m (Env.ty Γ k)) (eval n u m Γ)
  | sAppCong (n u m : Nat) (Γ : Env E n u m) (x : Tm E n u m) :
    Frame E (eval n u m Γ) (eval n u m Γ)
  | sTAppCong (n u m : Nat) (Γ : Env E n u m) (A : Ty E n) :
    Frame E (eval n u m Γ) (eval n u m Γ)
  | sCAppCong (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) :
    Frame E (eval n u m Γ) (eval n u m Γ)
  | sCastCong (n u m : Nat) (Γ : Env E n u m) (g : Co E n u) :
    Frame E (eval n u m Γ) (eval n u m Γ)
  | sCaseCong (z : Nat) (ks : Alternatives z) (b c d : Fin z → Nat) (n u m : Nat)
    (Γ : Env E n u m) (A : Ty E n) (rhs : (i : Fin z) → Tm E (n + b i) (u + c i) (m + d i)) :
    Frame E (eval n u m Γ) (eval n u m Γ)

def fill : ∀ {i j}, Frame E i j → Config E i → Config E j
  | _,_,.observe => id
  | _,_,.sTAbsCong _ _ _ k _ => tabs k
  | _,_,.sAppCong _ _ _ _ x => fun e => app e x
  | _,_,.sTAppCong _ _ _ _ A => fun e => tapp e A
  | _,_,.sCAppCong _ _ _ _ g => fun e => capp e g
  | _,_,.sCastCong _ _ _ _ g => fun e => castTm e g
  | _,_,.sCaseCong _ ks b c d _ _ _ _ A rhs => fun e => cases ks b c d A e rhs

inductive Root [Decl E E] (env : Parameter E) (Holds : Judgment E → Prop)
    (Final : ∀ i, Config E i → Prop) : ∀ i, Config E i → Config E i → Prop where
  | sBeta (n u m : Nat) (Γ : Env E n u m) (A : Ty E n) (e : Tm E n u (m + 1)) (x : Tm E n u m) :
    Root env Holds Final (eval n u m Γ) (app (lam A e) x)
      (subst tvar cvar (snoc var x) e)
  | sTBeta (n u m : Nat) (k : Kind) (Γ : Env E n u m) (v : Tm E (n + 1) u m) (A : Ty E n)
    (_ : (Final (val (n + 1) u m (Env.ty Γ k)) v)) :
    Root env Holds Final (eval n u m Γ) (tapp (tabs k v) A)
      (subst (snoc tvar A) cvar var v)
  | sCBeta (n u m : Nat) (k : Kind) (r : Role) (Γ : Env E n u m) (A B : Ty E n) (e : Tm E n (u + 1) m)
    (g : Co E n u) :
    Root env Holds Final (eval n u m Γ) (capp (cabs k r A B e) g)
      (subst tvar (snoc cvar g) var e)
  | sIota (n u m z p : Nat) (ks : Alternatives z) (b c d : Fin z → Nat) (i : Fin z) (as : Fin p → Ty E n)
    (ts : Fin (b i) → Ty E n) (gs : Fin (c i) → Co E n u) (xs : Fin (d i) → Tm E n u m)
    (rhs : ∀ j, Tm E (n + b j) (u + c j) (m + d j)) (Γ : Env E n u m) (A : Ty E n) :
    Root env Holds Final (eval n u m Γ)
      (cases ks b c d A (con (ks.val i) (joinVec as ts) gs xs) rhs)
      (subst (joinVec tvar ts) (joinVec cvar gs) (joinVec var xs) (rhs i))
  | sTrans (n u m : Nat) (Γ : Env E n u m) (v : Tm E n u m)
    (g h : Co E n u) (_ : (Final (val n u m Γ) v)) :
    Root env Holds Final (eval n u m Γ) (castTm (castTm v g) h)
      (castTm v (trans g h))
  | sPush (n u m : Nat) (Γ : Env E n u m) (v : Tm E n u m) (g : Co E n u) (x : Tm E n u m) (A B : Ty E n)
    (_ : (Final (val n u m Γ) v ∧ Holds (.has Γ v (fn A B)))) :
    Root env Holds Final (eval n u m Γ) (app (castTm v g) x)
      (castTm (app v (castTm x (sym (nth 1 g)))) (nth 2 g))
  | sTPush (n u m : Nat) (k : Kind) (Γ : Env E n u m) (v : Tm E n u m) (g : Co E n u) (A : Ty E n)
    (B : Ty E (n + 1)) (_ : (Final (val n u m Γ) v ∧ Holds (.has Γ v (all k B)) ∧ Holds (.kind Γ A k))) :
    Root env Holds Final (eval n u m Γ) (tapp (castTm v g) A)
      (castTm (tapp v A) (inst g A))
  | sCPush (n u m : Nat) (k : Kind) (r : Role) (Γ : Env E n u m) (v : Tm E n u m)
    (g h : Co E n u) (A B C D F : Ty E n)
    (_ : Final (val n u m Γ) v ∧ Holds (.has Γ v (bin implies (propTy k r A B) C)) ∧
      Eqn.Witness ⟨k,r,D,F⟩ Holds Γ h) :
    Root env Holds Final (eval n u m Γ) (capp (castTm v g) h)
      (castTm (capp v (trans (trans (nth 1 (nth 1 g)) h) (sym (nth 2 (nth 1 g))))) (nth 2 g))
  | sAPush (n u m : Nat) (k : Kind) (Γ : Env E n u m) (v : Tm E (n + 1) u m) (g : Co E (n + 1) u)
    (_ : (Final (val (n + 1) u m (Env.ty Γ k)) v)) :
    Root env Holds Final (eval n u m Γ) (tabs k (castTm v g))
      (castTm (tabs k v) (allCo k g))
  | sKPush (n u m z p b c d : Nat) (s : KDecl E p b c d) (ks : Alternatives z) (l j w : Fin z → Nat)
    (as bs : Fin p → Ty E n) (ts : Fin b → Ty E n) (gs hs : Fin c → Co E n u) (xs ys : Fin d → Tm E n u m)
    (Γ : Env E n u m) (A : Ty E n) (i : Symbol Space.constructor) (η : Co E n u)
    (rhs : (i : Fin z) → Tm E (n + l i) (u + j i) (m + w i)) (_ :
      (env.constructors i = some ⟨p, b, c, d, s⟩ ∧ pushK env Holds Γ s η as bs ts gs hs xs ys)) :
    Root env Holds Final (eval n u m Γ)
      (cases ks l j w A (castTm (con i (joinVec as ts) gs xs) η) rhs) (cases ks l j w A (con i (joinVec bs ts) hs ys) rhs)

abbrev Component (E : Syntax) := Fragment (Judgment E) (Config E)

def host [Decl E E] (env : Parameter E) : Component E where
  rules := IC.collect (typing (env := env))
  values _ := IC.collect finalRules
  Frame _ _ := Frame E
  fill _ _ := fill
  root h v _ _ := Root env h v

end Languages.SystemFC
