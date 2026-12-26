import Languages.SystemFC.API.ST.Dynamics
import Languages.SystemFC.API.Control

/-! Public configurations. Specify syntax paths at composition so the base and every API refer to
the same tree. `ST.exec` adds an evaluation judgment. Segments visible to delimited
continuations include transitions into and out of `exec`. -/
namespace Languages.SystemFC
open ETS ETS.Binding

section
variable {P : Syntax}
local notation "E" => (P ⊕ₛ ST.Runtime.ops)

/-- Receive global declarations in public syntax and move them into internal syntax by the same
injection as terms. -/
def Parameter.extendRight (g : Parameter P) (R : Syntax) : Parameter (P ⊕ₛ R) :=
  let liftEq : ∀ {n}, Eqn P n → Eqn (P ⊕ₛ R) n := fun q =>
    ⟨q.k,q.r,Signature.extendRight R q.lhs,Signature.extendRight R q.rhs⟩
  { adt := g.adt
    nt := g.nt
    families := g.families
    axioms := fun a => (g.axioms a).map fun (ks,q) => (ks,liftEq q)
    constructors := fun c => (g.constructors c).map fun ⟨p,b,k,m,d⟩ =>
      ⟨p,b,k,m,d.parent,d.params,d.locals,fun i => liftEq (d.eqs i),
        fun i => Signature.extendRight R (d.fields i)⟩ }

/-- The left side gives FC judgments; the right types configurations including dynamic
declarations and the evaluation stack. `Stack` is a static configuration rule premise and adds
no condition to dynamic steps. -/
abbrev ST.MachineJudgment (S : Syntax) :=
  Judgment S ⊕ (Σ i : ST.Mode S, ST.World S × ST.Config S i × ST.Spec S i)

private def ST.assemble [Decl E E] [Signature.Path ST.ops E]
    (g : Parameter P) (shared : Component E) (extra : Fragment (Judgment E) (ST.Config E)) : Language :=
  let a := host (g.extendRight ST.Runtime.ops) ⊕ₗ shared
  let common : Fragment (Judgment E) (ST.Config E) :=
    Fragment.embed (C := SystemFC.Config E) Sum.inl (fun _ => rfl) a.rules a.values a.Frame a.fill
      (fun h v F act _ => a.root h v F act)
  let L := (common ⊕ₗ ST.component ⊕ₗ extra).language (T := ST.Spec E) (.inl .top) ST.typingJudgment
  { Judgment := ST.MachineJudgment E
    staticRules := L.staticRules.map Sum.inl ⊕ᵢ
      (⋃ᵢ i : ST.Mode E, ⋃ᵢ w : ST.World E, ⋃ᵢ x : ST.Config E i, ⋃ᵢ A : ST.Spec E i,
        ⋃ᵢ _stack : PLift (ST.Stack (F := L.dyn.Frame) L.dyn.fill (Derives L.staticRules) w i x),
          [Sum.inl (ST.typingJudgment i x A)] ─── Sum.inr ⟨i,w,x,A⟩)
    dyn := {
      Mode := ST.Mode E
      Config := fun i => ST.World E × ST.Config E i
      Frame := L.dyn.Frame
      fill := fun f z => (z.1,L.dyn.fill f z.2)
      finalRules := IC.facts fun z => L.dyn.Final z.1 z.2.2
      root := fun i x y => (y.1 = ST.World.afterRoot x.1 i x.2 ∧ L.dyn.root i x.2 y.2) ∨
        ST.Allocation (Derives L.staticRules) i x y }
    Spec := ST.Spec E
    typingJudgment := fun i x A => .inr ⟨i,x.1,x.2,A⟩
    start := .inl .top }
end

abbrev WithST.source := ST.ops
instance : Signature.Path ST.ops WithST.source := .here
abbrev WithST.ops := WithST.source ⊕ₛ ST.Runtime.ops
instance : Signature.Path ST.ops WithST.ops := .left .here

def WithST (g : WithPrelude WithST.source) := ST.assemble g.val .empty .empty

namespace WithST
/-- Public terms cannot mention locations, regions, active stores or internal `seq`. -/
def initial (x : Tm source 0 0 0) : ST.World ops × Tm ops 0 0 0 :=
  ([], Signature.extendRight ST.Runtime.ops x)

def Typed (g : WithPrelude source) (x : Tm source 0 0 0) (A : Ty source 0) : Prop :=
  OK (WithST g) (WithST g).start (initial x) (Signature.extendRight ST.Runtime.ops A)

def PreservationReq (g : WithPrelude source) :=
  WellFormed (g.val.extendRight ST.Runtime.ops) (Derives (WithST g).staticRules ∘ Sum.inl)
def ProgressReq (g : WithPrelude source) := GoodAxioms (g.val.extendRight ST.Runtime.ops)
def progressGoal := Guarantees.progressGoal WithST PreservationReq ProgressReq
def preservationGoal := Guarantees.preservationGoal WithST PreservationReq
def soundnessGoal := Guarantees.soundnessGoal WithST PreservationReq ProgressReq
end WithST

abbrev Full.source := WithST.source ⊕ₛ Prompt.ops ⊕ₛ Control.ops
instance : Signature.Path ST.ops Full.source := .left .here
instance : Signature.Path Prompt.ops Full.source := .right (.left .here)
instance : Signature.Path Control.ops Full.source := .right (.right .here)
abbrev Full.ops := (Full.source ⊕ₛ Control.Runtime.ops) ⊕ₛ ST.Runtime.ops
instance : Signature.Path ST.ops Full.ops := .left (.left (.left .here))
instance : Signature.Path Prompt.ops Full.ops := .left (.left (.right (.left .here)))
instance : Signature.Path Control.ops Full.ops := .left (.left (.right (.right .here)))
instance : Signature.Path Control.Runtime.ops Full.ops := .left (.right .here)

/-- Only Prompt adds global declarations. Control refers to the same answer types. -/
abbrev Full.Input := WithPrelude Full.source × Prompt.Answers Full.source

private def Full.inject {i} (x : Tree (SystemFC.ops ⊕ₛ Full.source).container i) :
    Tree (SystemFC.ops ⊕ₛ Full.ops).container i :=
  Signature.extendRight ST.Runtime.ops (Signature.extendRight Control.Runtime.ops x)

def Full (g : Full.Input) : Language :=
  let answers : Prompt.Answers Full.ops := fun k => (g.2 k).map Full.inject
  ST.assemble (g.1.val.extendRight Control.Runtime.ops) (Prompt.component answers)
    (Control.component (C := ST.Config Full.ops) Sum.inl (fun _ => rfl) answers)

namespace Full
def initial (x : Tm source 0 0 0) : ST.World ops × Tm ops 0 0 0 := ([],inject x)
def Typed (g : Input) (x : Tm source 0 0 0) (A : Ty source 0) : Prop :=
  OK (Full g) (Full g).start (initial x) (inject A)

private def parameters (g : Input) :=
  (g.1.val.extendRight Control.Runtime.ops).extendRight ST.Runtime.ops
def PreservationReq (g : Input) :=
  WellFormed (parameters g) (Derives (Full g).staticRules ∘ Sum.inl)
def ProgressReq (g : Input) := GoodAxioms (parameters g)
def progressGoal := Guarantees.progressGoal Full PreservationReq ProgressReq
def preservationGoal := Guarantees.preservationGoal Full PreservationReq
def soundnessGoal := Guarantees.soundnessGoal Full PreservationReq ProgressReq
end Full
end Languages.SystemFC
