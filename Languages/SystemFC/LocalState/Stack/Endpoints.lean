import Languages.SystemFC.LocalState.Stack.ValueStack

/-! `castPure` and moving casts through constructors expose result type arguments. Kinds do not
establish issuance of retired regions, so derive issuance at both endpoints from evidence
syntax and the public nature of global axioms. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n p d m : Nat} {w : World ops} {A B : Ty ops n}

theorem plainPublic {i} (x : Tree (SystemFC.ops ⊕ₛ source).container i) :
    plain w d (Signature.extendRight Runtime.ops x) := by
  induction x with
  | @node i a f ih =>
    rcases i with ⟨s,γ⟩
    rcases a with v|a|a
    · cases s <;> intro j <;> cases j
    all_goals cases s <;> exact ih

theorem plainTyApp : plain w d (tyapp A B) ↔ plain w d A ∧ plain w d B :=
  ⟨fun h => ⟨plain_scope.mp (h true),plain_scope.mp (h false)⟩,
    fun ⟨a,b⟩ => by rintro (_|_); exact plain_scope.mpr b; exact plain_scope.mpr a⟩

theorem plainApps {h} {ts : Fin p → Ty ops n} :
    plain w d (tyApps h ts) ↔ plain w d (constant (n := n) h) ∧ ∀ i, plain w d (ts i) := by
  induction p with
  | zero => simp [tyApps]
  | succ p ih =>
    rw [Base.appsSucc,plainTyApp,ih]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,?_⟩
      intro i; cases i using Fin.lastCases with
      | last => exact c
      | cast i => exact b i
    · exact fun ⟨a,b⟩ => ⟨⟨a,fun i => b i.castSucc⟩,b _⟩

theorem plainBin {h} : plain w d (bin h A B) ↔ plain w d A ∧ plain w d B := by
  have c : plain w d (constant (n := n) h) := by
    intro j; cases j; apply plain_scope.mpr
    cases h with
    | node o f =>
      rcases o with v|a|a|a
      · intro j; cases j
      all_goals cases a <;> intro j <;> cases j
  simp [bin,plainTyApp,c]

theorem plainSubTy {σ : Fin p → Ty ops n} {T : Ty ops p}
    (h : plain w d T) (s : ∀ i, plain w d (σ i)) : plain w d (substTy σ T) := by
  have stat : ∀ {l j k} {U : Ty ops l}, plain w j U → plain w k U :=
    fun a => staticPlain (fun h => h) (fun _ => id) a
  exact stat (plainSubstTy (stat h) (fun _ => id) (fun i => stat (s i)))

private theorem plainInst {T : Ty ops (n+1)} {k}
    (h : plain w d (all k T)) (a : plain w d A) : plain w d (substTy (snoc tvar A) T) := by
  refine plainSubTy (plain_scope.mp (h ())) ?_
  intro i
  cases i using Fin.lastCases with
  | last => rw [snoc_last]; exact a
  | cast i => rw [snoc_castSucc]; intro j; cases j

private def Endpoints (w : World ops) (d : Nat) : Judgment ops → Prop
  | .coEq (u := u) _ q _ A B => u = 0 → plain w d q → plain w d A ∧ plain w d B
  | _ => True

theorem plainEndpoints {Γ : Env ops n 0 m} {q r}
    (h : Holds g (.coEq Γ q r A B)) (a : plain w d q) : plain w d A ∧ plain w d B := by
  suffices cases : IC.Cases (rules g) (rules g) (Endpoints w d) from cases.derive h rfl a
  refine staticCases ?_ ?_
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> obtain ⟨rfl⟩ := s <;> try exact True.intro
    all_goals intro z b
    case coVar => rename_i i; cases z; nomatch i
    case coRefl => exact ⟨plain_scope.mp (b ()),plain_scope.mp (b ())⟩
    case coPhantom => exact ⟨plain_scope.mp (b true),plain_scope.mp (b false)⟩
    case coSym => exact (ih (0 : Fin 1) z (plain_scope.mp (b ()))).symm
    case coSub => exact ih (0 : Fin 1) z (plain_scope.mp (b ()))
    case coTrans =>
      exact ⟨(ih (0 : Fin 2) z (plain_scope.mp (b true))).1,
        (ih (1 : Fin 2) z (plain_scope.mp (b false))).2⟩
    case coAxiom =>
      rename_i decl
      obtain ⟨⟨_,q⟩,_,e⟩ := Option.map_eq_some_iff.mp decl
      cases e
      exact ⟨plainSubTy (plainPublic q.lhs) (fun i => plain_scope.mp (b i)),
        plainSubTy (plainPublic q.rhs) (fun i => plain_scope.mp (b i))⟩
    case coApp =>
      obtain ⟨u,v⟩ := ih (0 : Fin 4) z (plain_scope.mp (b true))
      obtain ⟨x,y⟩ := ih (1 : Fin 4) z (plain_scope.mp (b false))
      exact ⟨plainTyApp.mpr ⟨u,x⟩,plainTyApp.mpr ⟨v,y⟩⟩
    case coTyCon =>
      have h (i) := ih (.inr i) z (plain_scope.mp (b (.inr i)))
      constructor <;> apply plainApps.mpr
      · exact ⟨(fun _ => plain_scope.mpr (plain_scope.mp (b (.inl ())))),fun i => (h i).1⟩
      · exact ⟨(fun _ => plain_scope.mpr (plain_scope.mp (b (.inl ())))),fun i => (h i).2⟩
    case coFamily =>
      have h (i) := ih (.inr i) z (plain_scope.mp (b i))
      exact ⟨(fun i => plain_scope.mpr (h i).1),fun i => plain_scope.mpr (h i).2⟩
    case coAll =>
      obtain ⟨x,y⟩ := ih (0 : Fin 3) z (plain_scope.mp (b ()))
      exact ⟨(fun _ => plain_scope.mpr x),fun _ => plain_scope.mpr y⟩
    case coNth =>
      obtain ⟨x,y⟩ := ih (0 : Fin 1) z (plain_scope.mp (b ()))
      exact ⟨(plainApps.mp x).2 _,(plainApps.mp y).2 _⟩
    case coLeft | coRight =>
      obtain ⟨x,y⟩ := ih (0 : Fin 3) z (plain_scope.mp (b ()))
      first | exact ⟨(plainTyApp.mp x).1,(plainTyApp.mp y).1⟩
            | exact ⟨(plainTyApp.mp x).2,(plainTyApp.mp y).2⟩
    case coInst =>
      obtain ⟨x,y⟩ := ih (0 : Fin 2) z (plain_scope.mp (b true))
      exact ⟨plainInst x (plain_scope.mp (b false)),plainInst y (plain_scope.mp (b false))⟩
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> obtain ⟨rfl⟩ := s <;> try exact True.intro
    all_goals
      intro z b
      obtain ⟨x,y⟩ := ih (0 : Fin 1) z (plain_scope.mp (b ()))
      first | exact ⟨(plainBin.mp x).1,(plainBin.mp y).1⟩
            | exact ⟨(plainBin.mp x).2,(plainBin.mp y).2⟩

end Languages.SystemFC.WithST
