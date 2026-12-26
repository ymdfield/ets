import Languages.SystemF.API.ST.Syntax

/-! Bind the dynamic environment of Moggi & Sabry §6.3 locally. After discarding a local store,
`hide` retains region and address declarations appearing in the result or in types in other
stores. -/
namespace Languages.SystemF.ST
open ETS ETS.Binding ST.Runtime

variable {E : Syntax} [Signature.Path ST.ops E]

def primitives : IC (SystemF.Judgment E) :=
  ⋃ᵢ n : Nat, ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E n m, ⋃ᵢ p : Prim,
    [] ─── .has Γ (op p) (renameTy Fin.elim0 (scheme p))

variable {n m : Nat}
abbrev StoreTy (E : Syntax) (n : Nat) (D : Runtime.Scope) :=
  Fin D.cells → Ty E (n+D.regions)

def extendStore (Γ : Env E n m) (D : Runtime.Scope) (W : StoreTy E n D) :
    Env E (n+D.regions) (m+D.cells) :=
  Fin.addCases (fun i => renameTy (Fin.castAdd D.regions) (Γ i))
    (fun i => stref (tvar (Fin.natAdd n (D.address i).1)) (W i))

/-- `B` may refer to the current state type. `W` may additionally refer to state types of
completed inner computations. Stored terms must be well typed in every cell of the current
region. -/
def storePremises (Γ : Env E n m) (r k : Nat) (D : Runtime.Scope)
    (W : StoreTy E n (D.active r k)) (h : Fin k → Body E n m (D.active r k))
    (e : Body E n m (D.active r k)) (B : Ty E (n+(D.regions+1))) :
    IC.Positions (SystemF.Judgment E) :=
  let Δ := extendStore Γ (D.active r k) W
  ⟨Option (Fin k), fun
    | none => .has Δ e (st (tvar (Fin.natAdd n (0 : Fin (D.regions+1)))) B)
    | some i => .has Δ (h i) (W (i.castAdd D.cells))⟩

def runtime [Signature.Path Runtime.ops E] : IC (SystemF.Judgment E) :=
  ⋃ᵢ n : Nat, ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E n m,
    ([] ─── .has Γ getST (renameTy Fin.elim0 (scheme .readSTRef))) ⊕ᵢ
    ([] ─── .has Γ setST (renameTy Fin.elim0 setScheme)) ⊕ᵢ
    (⋃ᵢ D : Runtime.Scope, ⋃ᵢ A : Ty E n,
      (⋃ᵢ W : StoreTy E n D, ⋃ᵢ e : Body E n m D,
        [.has (extendStore Γ D W) e (renameTy (Fin.castAdd D.regions) A)] ───
          .has Γ (hide D e) A) ⊕ᵢ
      (⋃ᵢ r : Nat, ⋃ᵢ k : Nat, ⋃ᵢ W : StoreTy E n (D.active r k),
        ⋃ᵢ h : Fin k → Body E n m (D.active r k), ⋃ᵢ e : Body E n m (D.active r k),
          let B := renameTy (Fin.castAdd (D.regions+1)) A
          IC.inferEach (storePremises Γ r k D W h e B) (.has Γ (run r k D h e) A))) ⊕ᵢ
    (⋃ᵢ x : Tm E n m, ⋃ᵢ y : Tm E n m, ⋃ᵢ A : Ty E n, ⋃ᵢ B : Ty E n,
      [.has Γ x A, .has Γ y B] ─── .has Γ (Runtime.seq x y) B)

end Languages.SystemF.ST
