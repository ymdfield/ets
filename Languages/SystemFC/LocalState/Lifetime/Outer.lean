import Languages.SystemFC.LocalState.Lifetime.Return

/-! Exit does not rewrite outer frames. If their context has no declaration for the exiting
region, `retire` fixes type annotations, evidence and unevaluated terms. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
local notation "S" => (SystemFC.ops ⊕ₛ WithST.ops)
variable {g : WithPrelude source} {n u m d r l : Nat} {Γ : Env ops n u m}
  {w : World ops}

private theorem fixedChild {s} {γ δ : V.Scope s} {x : (S).Term s γ} {e : γ = δ}
    (h : retire r x = x) : retire r (inScope x e) = inScope x e := by cases e; exact h

private def FixedCo (r : Nat) : Judgment ops → Prop
  | .coEq Γ γ _ _ _ => unused Γ r → retire r γ = γ
  | _ => True

theorem retireCoFixed {γ role A B} (a : Holds g (.coEq Γ γ role A B)) (fresh : unused Γ r) :
    retire r γ = γ := by
  suffices cases : IC.Cases (rules g) (rules g) (FixedCo r) from cases.derive a fresh
  refine staticCases ?_ ?_
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
    all_goals intro f
    case coVar => rfl
    all_goals apply congrArg (Tree.node _); funext i
    case coAxiom => exact fixedChild (retireFixed r (ps (.inr i)) f)
    case coFamily => exact fixedChild (ih (.inr i) f)
    case coTyCon =>
      cases i with
      | inl => exact fixedChild (retireHead r _)
      | inr i => exact fixedChild (ih (.inr i) f)
    case coAll => cases i; exact fixedChild (ih (0 : Fin 3) (unusedTy.mpr f))
    case coRefl => cases i; exact fixedChild (retireFixed r (ps (0 : Fin 1)) f)
    case coSub | coSym | coNth => cases i; exact fixedChild (ih (0 : Fin 1) f)
    case coLeft | coRight => cases i; exact fixedChild (ih (0 : Fin 3) f)
    case coApp =>
      cases i
      · exact fixedChild (ih (1 : Fin 4) f)
      · exact fixedChild (ih (0 : Fin 4) f)
    case coTrans | coPhantom | coInst =>
      cases i <;> first | exact fixedChild (ih (0 : Fin 2) f)
                        | exact fixedChild (ih (1 : Fin 2) f)
                        | exact fixedChild (retireFixed r (ps (0 : Fin 2)) f)
                        | exact fixedChild (retireFixed r (ps (1 : Fin 2)) f)
  · rintro j ⟨rule,s⟩ ps ih
    cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
    all_goals
      intro f
      apply congrArg (Tree.node _)
      funext i; cases i; exact fixedChild (ih (0 : Fin 1) f)

private def FixedTerm (w : World ops) (d r : Nat) : Judgment ops → Prop
  | .has Γ x _ => unused Γ r → plain w d x → retire r x = x
  | _ => True

private theorem fixedCore :
    IC.Cases (rules g) (IC.collect (typing (env := globals g))) (FixedTerm w d r) := by
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro f p
  case tmVar => rfl
  all_goals apply congrArg (Tree.node _); funext i
  case tmData => cases i
  case tmAbs =>
    cases i
    · exact fixedChild (ih (0 : Fin 1) f (plain_scope.mp (p false)))
    · exact fixedChild (retireFixed r (Base.validTmInv (validOfHas (ps (0 : Fin 1)))) f)
  case tmApp =>
    cases i
    · exact fixedChild (ih (1 : Fin 2) f (plain_scope.mp (p false)))
    · exact fixedChild (ih (0 : Fin 2) f (plain_scope.mp (p true)))
  case tmTAbs =>
    cases i; exact fixedChild (ih (0 : Fin 1) (unusedTy.mpr f) (plain_scope.mp (p ())))
  case tmTApp | tmCApp | tmCast =>
    cases i
    · first | exact fixedChild (retireFixed r (ps (1 : Fin 2)) f)
            | exact fixedChild (retireCoFixed (ps (1 : Fin 2)) f)
    · exact fixedChild (ih (0 : Fin 2) f (plain_scope.mp (p true)))
  case tmCAbs =>
    obtain ⟨x,y⟩ := Base.kindPropInv (Base.validCoInv (validOfHas (ps (0 : Fin 1))))
    rcases i with (_|_)|⟨⟩
    · exact fixedChild (retireFixed r y f)
    · exact fixedChild (retireFixed r x f)
    · exact fixedChild (ih (0 : Fin 1) f (plain_scope.mp (p (.inr ()))))
  case tmCase =>
    rcases i with (_|_)|i
    · exact fixedChild (ih (.inl (0 : Fin 2)) f (plain_scope.mp (p (.inl false))))
    · exact fixedChild (retireFixed r (ps (.inl (1 : Fin 2))) f)
    · refine fixedChild (ih (.inr i) ?_ (plain_scope.mp (p (.inr i))))
      intro _ _ m
      obtain ⟨_,mem,_⟩ := storeBlock.mp m
      exact f _ _ mem
  case tmContra =>
    cases i
    · exact fixedChild (retireFixed r (ps (1 : Fin 2)) f)
    · have h := retireCoFixed (r := r) (ps (0 : Fin 2)) (fun _ _ mem => nomatch mem)
      apply fixedChild
      exact (retireRename r _ _).trans (congrArg (renameCo Fin.elim0 Fin.elim0) h)

private theorem fixedTerm (wf : PreservationReq g) {x A}
    (a : Holds g (.has Γ x A)) (fresh : unused Γ r) (p : plain w d x) :
    retire r x = x := by
  suffices cases : IC.Cases (rules g) (rules g) (FixedTerm w d r) from cases.derive a fresh p
  refine staticCases fixedCore ?_
  rintro j ⟨rule,s⟩ ps ih
  cases rule <;> rcases s with ⟨rfl⟩ <;> try exact True.intro
  all_goals intro f h
  case runTy => exact False.elim h
  case locTy =>
    rename_i t ys mem
    have ne : t ≠ r := by rintro rfl; exact f _ _ mem
    rw [retireLoc,retireFixed r (ps (0 : Fin 1)) f]
    simp [ne]
  all_goals apply congrArg (Tree.node _); funext i
  case primTy => cases i
  case retiredLocTy => cases i; exact fixedChild (retireFixed r (ps (0 : Fin 1)) f)
  case seqTy =>
    cases i
    · exact fixedChild (ih (1 : Fin 2) f (plain_scope.mp (h false)))
    · exact fixedChild (ih (0 : Fin 2) f (plain_scope.mp (h true)))
  case getTy =>
    obtain ⟨s,k⟩ := Base.kindBinInv (k := star) (l := star) (rs := [N,R]) rfl
      (termRegular wf (ps (0 : Fin 1)))
    rcases i with (_|_)|⟨⟩
    · exact fixedChild (retireFixed r k f)
    · exact fixedChild (retireFixed r s f)
    · exact fixedChild (ih (0 : Fin 1) f (plain_scope.mp (h (.inr ()))))
  case setTy =>
    obtain ⟨s,k⟩ := Base.kindBinInv (k := star) (l := star) (rs := [N,R]) rfl
      (termRegular wf (ps (0 : Fin 2)))
    rcases i with (_|_)|(_|_)
    · exact fixedChild (retireFixed r k f)
    · exact fixedChild (retireFixed r s f)
    · exact fixedChild (ih (1 : Fin 2) f (plain_scope.mp (h (.inr false))))
    · exact fixedChild (ih (0 : Fin 2) f (plain_scope.mp (h (.inr true))))

theorem finishOuter {j} {ks : Fin j → Kind} {ts : Fin l → Ty ops j} {x A}
    (wf : PreservationReq g) (live : w[r]? = some .live) (fresh : unused Γ r)
    (a : Holds g (.has Γ x A)) (le : d ≤ n) (p : plain w d x) : plain (World.finish w r ks ts) d x := by
  have q := finishUnused (ks := ks) (ts := ts) live fresh a le p
  rw [fixedTerm wf a fresh p] at q
  exact q

end Languages.SystemFC.WithST
