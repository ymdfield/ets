import Languages.SystemFC.LocalState.Preservation.EvalRoot
import Languages.SystemFC.Safety.Constructors.KPush

/-! Check any lifting evidence chosen by `sKPush`. In the phantom case use both endpoints of the
substitution image's evidence. Crossing a type binder does not rename regions. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime
variable {g : WithPrelude source} {n u m p b c d : Nat} {w : World ops}

theorem plainTrans {q h : Co ops n u} (a : plain w d q) (z : plain w d h) :
    plain w d (trans q h) := by
  rintro (_|_); exact plain_scope.mpr z; exact plain_scope.mpr a

private theorem plainLift {Γ : Env ops n u m} {σ : Fin p → Fin n ⊕ Co ops n u}
    {t r q} (a : Lift (globals g) (Holds g) Γ σ t r q) (z : u = 0)
    (img : ∀ i h, σ i = .inr h → plain w d h) (pt : plain w d t) : plain w d q := by
  induction a with
  | @ph n u m p Γ σ xs ys t ends =>
    cases z
    have both (i) : plain w d (xs i) ∧ plain w d (ys i) := by
      specialize ends i
      cases eq : σ i with
      | inl j =>
        rw [eq] at ends
        rw [ends.1,ends.2]
        constructor <;> intro k <;> cases k
      | inr h =>
        rw [eq] at ends
        obtain ⟨_,co⟩ := ends
        exact plainEndpoints co (img _ _ eq)
    rintro (_|_)
    · exact plain_scope.mpr (plainSubTy pt (fun i => (both i).2))
    · exact plain_scope.mpr (plainSubTy pt (fun i => (both i).1))
  | variableAt i _ e _ => exact img i _ e
  | subVar i e _ => exact fun _ => plain_scope.mpr (img i _ e)
  | unmappedN =>
    intro j; cases j; apply plain_scope.mpr; intro i; cases i
  | unmappedR =>
    intro j; cases j; apply plain_scope.mpr
    intro j; cases j; apply plain_scope.mpr; intro i; cases i
  | tyConst =>
    intro j; cases j; apply plain_scope.mpr
    exact fun _ => plain_scope.mpr (plain_scope.mp (pt ()))
  | tyConstApp _ _ ih =>
    obtain ⟨h,ts⟩ := plainApps.mp pt
    rintro (⟨⟩|i)
    · exact plain_scope.mpr (plain_scope.mp (h ()))
    · exact plain_scope.mpr (ih i z img (ts i))
  | ap _ _ _ _ ih jh =>
    obtain ⟨l,r⟩ := plainTyApp.mp pt
    rintro (_|_)
    · exact plain_scope.mpr (jh z img r)
    · exact plain_scope.mpr (ih z img l)
  | forallTy _ _ ih =>
    intro j; cases j; apply plain_scope.mpr
    refine ih z ?_ (plain_scope.mp (pt ()))
    intro i h e
    cases i using Fin.lastCases with
    | last => rw [snoc_last] at e; cases e
    | cast i =>
      rw [snoc_castSucc] at e
      rename_i σ _ _
      cases eq : σ i <;> rw [eq] at e <;> cases e
      exact (staticRename (s := .co) (fun h => h) _).mpr (img _ _ eq)
  | fam _ ih => exact fun i => plain_scope.mpr (ih i z img (plain_scope.mp (pt i)))
  | famR _ ih =>
    intro j; cases j; apply plain_scope.mpr
    exact fun i => plain_scope.mpr (ih i z img (plain_scope.mp (pt i)))

theorem plainPush {Γ : Env ops n 0 0} {s : KDecl ops p b c d} {i : Symbol .constructor}
    {ts : Fin b → Ty ops n} {gs hs : Fin c → Co ops n 0} {xs ys : Fin d → Tm ops n 0 0}
    {as bs : Fin p → Ty ops n} {η : Co ops n 0}
    (decl : (globals g).constructors i = some ⟨p,b,c,d,s⟩)
    (push : pushK (globals g) (Holds g) Γ s η as bs ts gs hs xs ys)
    (q : plain w n η) (old : plain w n (con i (joinVec as ts) gs xs)) :
    plain w n (con i (joinVec bs ts) hs ys) := by
  obtain ⟨t,a,x⟩ := (conStack (g := g) (Γ := Γ)).2.mp old
  have arg (j) : plain w n (ts j) := by
    have e := t (j.natAdd p)
    rw [joinVec,Fin.addCases_right] at e; exact e
  have par := (plainApps.mp (plainEndpoints push.1 q).2).2
  let σ := Sum.inr (α := Fin n) ∘ joinVec (fun i : Fin p => nth (i.val+1) η) (fun j => refl (ts j))
  have img (j h) (e : σ j = .inr h) : plain w n h := by
    cases Sum.inr.inj e
    cases j using Fin.addCases with
    | left i => rw [joinVec,Fin.addCases_left]; exact fun _ => plain_scope.mpr q
    | right i => rw [joinVec,Fin.addCases_right]; exact fun _ => plain_scope.mpr (arg i)
  obtain ⟨⟨_,_,_,_,s⟩,_,eq⟩ := Option.map_eq_some_iff.mp decl
  cases eq
  refine (conStack (g := g) (Γ := Γ)).2.mpr ⟨?_,?_,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left i => rw [joinVec,Fin.addCases_left]; exact par i
    | right i => rw [joinVec,Fin.addCases_right]; exact arg i
  · intro j
    obtain ⟨_,_,_,l,r,e⟩ := push.2.1 j
    rw [e]
    exact plainTrans (plainTrans (fun _ => plain_scope.mpr (plainLift l rfl img (plainPublic _))) (a j))
      (plainLift r rfl img (plainPublic _))
  · intro j
    obtain ⟨_,h,e⟩ := push.2.2 j
    rw [e]
    exact plainCast.mpr ⟨x j,plainLift h rfl img (plainPublic _)⟩

end Languages.SystemFC.WithST
