import Languages.SystemFC.Environment

/-! Represent `data Unit = ()` and `data Bool = False | True` by global FC declarations. Type and
constructor names occupy distinct namespaces. No `case` branch binds variables. -/
namespace Languages.SystemFC
variable {E : Syntax} {n u m : Nat}

def unitName : Symbol .dataType := ⟨0⟩
def boolName : Symbol .dataType := ⟨1⟩
def unitCon : Symbol .constructor := ⟨0⟩
def boolCon (b : Bool) : Symbol .constructor := if b then ⟨2⟩ else ⟨1⟩

def unitTy : Ty E n := constant (dataTy unitName)
def boolTy : Ty E n := constant (dataTy boolName)
def unitVal : Tm E n u m := dataCon unitCon
def boolVal (b : Bool) : Tm E n u m := dataCon (boolCon b)

def caseUnit (A : Ty E n) (e x : Tm E n u m) :=
  cases (z := 1) ⟨fun _ => unitCon, fun _ _ _ => Subsingleton.elim ..⟩
    (fun _ => 0) (fun _ => 0) (fun _ => 0) A e (fun _ => x)

def caseBool (A : Ty E n) (e x y : Tm E n u m) :=
  let ks : Alternatives 2 := ⟨fun i => boolCon (i == 1), by
    intro i j h
    match i, j with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 | 1, 0 => contradiction⟩
  cases ks (fun _ => 0) (fun _ => 0) (fun _ => 0) A e (fun i => if i == 1 then x else y)

private def nullary (parent : Symbol .dataType) : KDecl E 0 0 0 0 :=
  ⟨parent, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩

def Parameter.standard : Parameter E :=
  { Parameter.empty with
    adt := fun i => if i = unitName ∨ i = boolName then some ⟨.star, Fin.elim0⟩ else none
    constructors := fun i =>
      if i = unitCon then some ⟨0,0,0,0,nullary unitName⟩
      else if i = boolCon false ∨ i = boolCon true then some ⟨0,0,0,0,nullary boolName⟩
      else none }

/-- Filtering by parent type rules out additions as well as missing or replaced constructors. -/
def Parameter.standardConstructors (g : Parameter E) (i : Symbol .constructor) :=
  (g.constructors i).filter fun ⟨_,_,_,_,s⟩ => decide (s.parent = unitName ∨ s.parent = boolName)

abbrev WithPrelude (E : Syntax) := {g : Parameter E //
  g.adt unitName = (Parameter.standard (E := E)).adt unitName ∧
  g.adt boolName = (Parameter.standard (E := E)).adt boolName ∧
  g.standardConstructors = Parameter.standard.standardConstructors}

def WithPrelude.standard : WithPrelude E := ⟨Parameter.standard, rfl, rfl, rfl⟩

end Languages.SystemFC
