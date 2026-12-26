import Languages.SystemFC.LocalState.Store.Stores

/-! Weakening fixing type variables visible in dynamic declarations. Under binders later variables
may move, but retired location declarations refer only to the initial variables. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {w : World ops} {d n p r i : Nat}

theorem plain_scope {s} {γ δ : V.Scope s} {x : (S).Term s γ} {h : γ = δ} :
    plain w d (inScope x h) ↔ plain w d x := by cases h; rfl

theorem plain_child {j a f} (h : plain w d (Tree.node (i := j) a f)) :
    ∀ k, plain w d (f k) := by
  rcases j with ⟨s,γ⟩
  rcases a with x | a | a | a
  · intro k; cases k
  · cases a <;> exact h
  · cases a <;> exact h
  · cases a <;> try exact h
    case region => intro k; cases k
    case loc => rintro ⟨⟩; exact h.2
    case run => exact False.elim h

theorem lookup_rename {A : Ty ops n} (h : World.lookup w d r i = some A)
    (ρ : Fin n → Fin p) (le : d ≤ p) (fix : ∀ j, j.val < d → (ρ j).val = j.val) :
    World.lookup w d r i = some (renameTy ρ A) := by
  unfold World.lookup at *
  cases e : w[r]? with
  | none => simp [e] at h
  | some a =>
    cases a with
    | live => simp [e] at h
    | @retired k ks t xs =>
      by_cases ok : t.val = k ∧ k ≤ d
      · have kp := Nat.le_trans ok.2 le
        by_cases kn : k ≤ n
        · cases m : xs[i]? with
          | none => simp [e,ok,kn,m] at h
          | some B =>
            simp [e,guard,ok,kn,m] at h
            subst A
            simp only [Base.renameTwice]
            have eq : (fun j : Fin k => ρ (j.castLE kn)) = Fin.castLE kp :=
              funext fun j => Fin.ext (fix _ (Nat.lt_of_lt_of_le j.isLt ok.2))
            rw [eq]; simp [guard,ok,kp,m]
        · simp [e,ok,kn] at h
      · simp [e,guard,ok] at h; cases h

theorem typeChild {γ δ : V.Scope .ty} {a : γ = scope n 0 0} {b : δ = scope p 0 0}
    {x : (S).Term .ty γ} {ρ : V.Ren .ty γ δ} {f : Fin n → Fin p}
    (eq : ∀ i, (ρ .ty trivial (Fin.cast (congrFun (congrFun a.symm .ty) trivial) i)).val = (f i).val) :
    inScope (V.rename S ρ x) b = renameTy f (inScope x a) := by
  subst γ δ
  change V.rename S ρ x = renameTy f x
  unfold renameTy
  congr 1
  funext v h j; cases v <;> first | contradiction | exact Fin.ext (eq j)

theorem plain_rename {s} {γ δ : V.Scope s} {x : (S).Term s γ}
    (h : plain w d x) (ρ : V.Ren s γ δ)
    (le : ∀ hv : V.sees s .ty, d ≤ γ .ty hv ∧ d ≤ δ .ty hv)
    (fix : ∀ (hv : V.sees s .ty) j, j.val < d → (ρ .ty hv j).val = j.val) :
    plain w d (V.rename S ρ x) := by
  suffices aux : ∀ {j} (x : Tree (S).container j), plain w d x →
      ∀ {δ} (ρ : V.Ren j.1 j.2 δ),
      (∀ hv : V.sees j.1 .ty, d ≤ j.2 .ty hv ∧ d ≤ δ .ty hv) →
      (∀ (hv : V.sees j.1 .ty) i, i.val < d → (ρ .ty hv i).val = i.val) →
      plain w d (V.rename S ρ x) from aux x h ρ le fix
  intro j x
  induction x with
  | @node j a f ih =>
    rcases j with ⟨s,γ⟩
    intro h δ ρ le fix
    rcases a with v|a
    · cases s <;> intro k <;> cases k
    have children (k) : plain w d (V.rename S ((V.ren S).lift (((S).children a).2 k) ρ) (f k)) := by
      apply ih k (plain_child h k)
      · intro hv
        let q := ((S).children a).2 k
        obtain ⟨l,t⟩ := le (q.subset _ hv)
        exact ⟨Nat.le_add_right_of_le l,Nat.le_add_right_of_le t⟩
      · intro hv i
        let q := ((S).children a).2 k
        change Fin (γ .ty (q.subset _ hv) + q.bind .ty hv) at i
        cases i using Fin.addCases with
        | left i =>
          dsimp only [Visibility.ren]
          erw [Fin.addCases_left]
          exact fix _ i
        | right i =>
          intro lt
          exact False.elim (Nat.not_lt_of_ge
            (Nat.le_add_right_of_le (le (q.subset _ hv)).1) lt)
    unfold Visibility.rename
    erw [Signature.Action.run_node]
    rcases a with a | a | a
    · cases a <;> exact children
    · cases a <;> exact children
    · cases a <;> try exact children
      case region => exact h
      case run => exact False.elim h
      case loc t i =>
        refine ⟨?_,children ()⟩
        cases t with
        | live => exact h.1
        | retired r =>
          have e := lookup_rename (w := w) (r := r) (i := i) (d := d)
            (A := inScope (f ()) (δ := scope (γ .ty trivial) 0 0)) h.1
            (ρ .ty trivial) (le trivial).2 (fix trivial)
          refine e.trans (congrArg some (typeChild ?_).symm)
          intro j
          dsimp only [Visibility.ren,Visibility.scopes,Signature.sum,Runtime.ops,Sum.elim,slot]
          erw [Fin.addCases_left]
          rfl

end Languages.SystemFC.WithST
