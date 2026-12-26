import Languages.SystemFC.LocalState.Typing.Kinding
import Languages.SystemFC.Safety.Typing.Formation

/-! Type formation in contexts extended with stores, and introduction and projection of state
argument equality. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open Base (kindConst kindApp coRefl coSub coTyCon)

variable {g : WithPrelude source} {n u m r : Nat} {Γ : Env ops n u m}
  {s t A B : Ty ops n} {γ : Co ops n u} {h : Heap ops n u m}

theorem storeKind (ok : Holds g (.valid (extendStore Γ r h.2.1))) :
    Holds g (.kind (extendStore Γ r h.2.1) (region (.live r)) star) :=
  liveKind ok (fun bad => bad _ h.2.1 (List.mem_cons_self ..))

theorem kindST (hs : Holds g (.kind Γ s star)) (ha : Holds g (.kind Γ A star)) :
    Holds g (.kind Γ (st s A) star) :=
  kindApp (kindApp (kindConst (h := stHead) (rs := [N,R]) (validOfKind hs) rfl) hs) ha

theorem stateEq (co : Holds g (.coEq Γ γ R (st s A) (st t B))) :
    Holds g (.coEq Γ (stateCo γ) N s t) :=
  .apply (.inr (.inl ⟨.stateEq _ _ _ Γ γ s A t B,⟨rfl⟩⟩)) (Fin.cases co (fun i => nomatch i))

theorem stateCong {j : TyConst ops}
    (decl : info (globals g) j = some (.arr star (.arr star star),[N,R]))
    (hs : Holds g (.kind Γ s star)) (ht : Holds g (.kind Γ t star))
    (ha : Holds g (.kind Γ A star)) (co : Holds g (.coEq Γ γ N s t)) :
    Holds g (.coEq Γ (tyConCo 2 j (snoc (fun _ => γ) (sub (refl A)))) R (bin j s A) (bin j t A)) := by
  have c := kindConst (validOfKind hs) decl
  refine coTyCon (xs := Fin.cases s (fun _ : Fin 1 => A)) (ys := Fin.cases t (fun _ : Fin 1 => A))
    (rs := Fin.cases N (fun _ : Fin 1 => R)) ⟨_,[],decl⟩
    (kindApp (kindApp c hs) ha) (kindApp (kindApp c ht) ha) ?_
  exact Fin.cases co (Fin.cases (coSub (coRefl ha)) (fun i => nomatch i))

theorem kindInStore (ok : Holds g (.valid (extendStore Γ r h.2.1)))
    (ha : Holds g (.kind Γ A star)) : Holds g (.kind (extendStore Γ r h.2.1) A star) := by
  rw [← Base.renameId A]
  exact kindRename ha ok (fun _ fresh _ _ mem => fresh _ _ (List.mem_cons_of_mem _ mem))
    id (fun _ => rfl)

end Languages.SystemFC.WithST
