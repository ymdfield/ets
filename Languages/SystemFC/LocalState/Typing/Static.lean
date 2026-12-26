import Languages.SystemFC.Composition
import Languages.SystemFC.Safety.Typing.Inversion

/-! Composed static derivations. Only configuration typing concludes a right-hand judgment.
Derivations of left-hand judgments coincide with derivations of `rules`. -/
namespace Languages.SystemFC.WithST
open ETS Languages.SystemFC.ST
variable {g : WithPrelude source}

abbrev finals : IC (Sigma (ST.Config ops)) :=
  mapFinal (C := SystemFC.Config ops) Sum.inl (fun _ => rfl)
    (IC.collect SystemFC.finalRules ⊕ᵢ IC.empty _) ⊕ᵢ
    (IC.collect ST.finalRules ⊕ᵢ IC.empty _)

abbrev rules (g : WithPrelude source) :=
  (IC.collect (SystemFC.typing (env := g.val.extendRight Runtime.ops)) ⊕ᵢ IC.empty _) ⊕ᵢ
    (IC.collect ST.typing ⊕ᵢ IC.empty _)
abbrev Holds (g : WithPrelude source) := Derives (rules g)
abbrev Frames (g : WithPrelude source) (i j : ST.Mode ops) :=
  MapFrame Sum.inl (fun a b : SystemFC.Mode ops => SystemFC.Frame ops a b ⊕ Empty) i j ⊕
    (ST.Frame ops (Holds g) i j ⊕ Empty)
abbrev act (g : WithPrelude source) : ∀ {i j}, Frames g i j → ST.Config ops i → ST.Config ops j :=
  sumFill (C := ST.Config ops)
    (mapFill (C := SystemFC.Config ops) Sum.inl (fun _ => rfl)
      (sumFill (C := SystemFC.Config ops) (G := fun _ _ => Empty) SystemFC.fill (fun e => nomatch e)))
    (sumFill (C := ST.Config ops) (G := fun _ _ => Empty) (ST.fill (Holds := Holds g))
      (fun e => nomatch e))
abbrev Stacked (g : WithPrelude source) := ST.Stack (F := Frames g) (act g) (Holds g)

abbrev globals (g : WithPrelude source) := g.val.extendRight Runtime.ops

theorem holds_iff {j : Judgment ops} :
    Derives (WithST g).staticRules (.inl j) ↔ Holds g j := by
  constructor
  · let motive : ST.MachineJudgment ops → Prop := Sum.elim (Holds g) (fun _ => True)
    suffices cases : IC.Cases (WithST g).staticRules (WithST g).staticRules motive from
      fun h => cases.derive h
    rintro j (⟨i,s,rfl⟩ | ⟨_,_,_,_,_,⟨rfl⟩⟩) _ ih
    · exact Derives.apply s ih
    · exact True.intro
  · intro h
    induction h with
    | apply s _ ih => exact .apply (.inl ⟨_,s,rfl⟩) ih

theorem wellFormed : PreservationReq g ↔ WellFormed (globals g) (Holds g) := by
  have e : Derives (WithST g).staticRules ∘ Sum.inl = Holds g :=
    funext fun _ => propext holds_iff
  unfold PreservationReq
  rw [e]

theorem ok_iff {i : ST.Mode ops} {w : World ops} {x : ST.Config ops i} {A : ST.Spec ops i} :
    OK (WithST g) i (w,x) A ↔ Stacked g w i x ∧ Holds g (ST.typingJudgment i x A) := by
  constructor
  · intro h
    obtain ⟨(⟨_,_,e⟩ | ⟨_,_,_,_,⟨p⟩,⟨e⟩⟩),ps⟩ := h
    · cases e
    · cases e
      exact ⟨p,holds_iff.mp (ps (0 : Fin 1))⟩
  · rintro ⟨s,h⟩
    exact .apply (.inr ⟨i,w,x,A,⟨s⟩,⟨rfl⟩⟩) (Fin.cases (holds_iff.mpr h) (fun i => nomatch i))

theorem staticCases {P : Judgment ops → Prop}
    (fc : IC.Cases (rules g) (IC.collect (SystemFC.typing (env := globals g))) P)
    (st : IC.Cases (rules g) (IC.collect ST.typing) P) : IC.Cases (rules g) (rules g) P :=
  .sum (.sum fc .empty) (.sum st .empty)

theorem last {j} (h : Holds g j) :
    IC.Last (rules g) (IC.collect (SystemFC.typing (env := globals g))) j ∨
    IC.Last (rules g) (IC.collect ST.typing) j := by
  rcases h with ⟨((s|z)|(s|z)),ps⟩
  · exact .inl ⟨s,ps⟩
  · cases z
  · exact .inr ⟨s,ps⟩
  · cases z

instance : Base.CoreRules (rules g) (globals g) where
  intro := fun ⟨s,ps⟩ => .apply (.inl (.inl s)) ps
  invert := by
    intro j h base
    rcases last h with a | ⟨⟨r,s⟩,_⟩
    · exact a
    · exfalso; apply base
      cases r <;> rcases s with ⟨rfl⟩ <;> exact True.intro

theorem extension {j} (h : Holds g j) (ext : Base.Foreign j) :
    IC.Last (rules g) (IC.collect ST.typing) j := by
  rcases last h with ⟨⟨r,s⟩,_⟩ | a
  · cases r <;> rcases s with ⟨rfl⟩ <;> exact False.elim ext
  · exact a

end Languages.SystemFC.WithST
