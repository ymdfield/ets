import Languages.SystemFC.LocalState.Store.Beta

/-! Introduction of public operations and ordinary evaluation of writes and updates. Discard the
reference returned by `setST` in the continuation. For strict update reuse the typing
derivation for the first argument of `seq` too. -/
namespace Languages.SystemFC.WithST
open ETS ETS.Binding Languages.SystemFC.ST ST.Runtime Kind Role
open Base (kindVar appHas tappHas substApp substConstant substAll validTm varHas)
variable {g : WithPrelude source} {n u m : Nat} {Γ : Env ops n u m}
  {s A B C : Ty ops n} {x y : Tm ops n u m}

theorem primHas (ok : Holds g (.valid Γ)) (p : Prim) :
    Holds g (.has Γ (ST.op p) (substTy (tvar ∘ Fin.elim0) (scheme p))) := by
  erw [← Base.renameAsSubst Fin.elim0 (scheme p)]
  exact .apply (.inr (.inl ⟨.primTy _ _ _ Γ p,⟨rfl⟩⟩)) (Fin.cases ok (fun i => nomatch i))

theorem instHas {p} {σ : Fin p → Ty ops n} {T : Ty ops (p+1)}
    (f : Holds g (.has Γ x (substTy σ (all star T)))) (a : Holds g (.kind Γ A star)) :
    Holds g (.has Γ (tapp x A) (substTy (snoc σ A) T)) := by
  rw [substAll] at f
  rw [← Base.instLast]
  exact tappHas f a

theorem op2Has {p} {T : Ty ops 2} (e : scheme p = all star (all star T))
    (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star)) :
    Holds g (.has Γ (op2 p s A) (substTy (snoc (snoc (tvar ∘ Fin.elim0) s) A) T)) := by
  have h := primHas (validOfKind k) p
  rw [e] at h
  exact instHas (instHas h k) a

theorem retHas (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star))
    (t : Holds g (.has Γ x A)) : Holds g (.has Γ (ret s A x) (st s A)) := by
  have h := op2Has (p := .pure) rfl k a
  instantiateOp h
  exact appHas h t

theorem newHas (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star))
    (t : Holds g (.has Γ x A)) : Holds g (.has Γ (newSTRef A s x) (st s (stref s A))) := by
  have h := op2Has (p := .newSTRef) rfl a k
  instantiateOp h
  exact appHas h t

theorem readHas (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star))
    (t : Holds g (.has Γ x (stref s A))) : Holds g (.has Γ (readSTRef s A x) (st s A)) := by
  have h := op2Has (p := .readSTRef) rfl k a
  instantiateOp h
  exact appHas h t

theorem writeHas (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star))
    (t : Holds g (.has Γ x (stref s A))) (v : Holds g (.has Γ y A)) :
    Holds g (.has Γ (writeSTRef s A x y) (st s unitTy)) := by
  have h := op2Has (p := .writeSTRef) rfl k a
  instantiateOp h
  exact appHas (appHas h t) v

theorem bindHas (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star))
    (b : Holds g (.kind Γ B star)) (t : Holds g (.has Γ x (st s A)))
    (v : Holds g (.has Γ y (fn A (st s B)))) :
    Holds g (.has Γ (bindM s A B x y) (st s B)) := by
  have h := instHas (op2Has (p := .bind) rfl k a) b
  instantiateOp h
  exact appHas (appHas h t) v

theorem lamHas {e : Tm ops n u (m+1)} (h : Holds g (.has (.tm Γ A) e B)) :
    Holds g (.has Γ (lam A e) (fn A B)) :=
  Base.CoreRules.apply ⟨.tmAbs _ _ _ Γ A e B,⟨rfl⟩⟩ (Fin.cases h (fun i => nomatch i))

private theorem preludeHas {i j} (ok : Holds g (.valid Γ))
    (e : (Parameter.standard (E := source)).standardConstructors i =
      some ⟨0,0,0,0,⟨j,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩⟩) :
    Holds g (.has Γ (dataCon i) (constant (dataTy j))) := by
  rw [← g.property.2.2] at e
  unfold Parameter.standardConstructors at e
  have decl := (Option.filter_eq_some_iff.mp e).1
  have d : (globals g).constructors i =
      some ⟨0,0,0,0,⟨j,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩⟩ := by
    unfold globals Parameter.extendRight
    simp only [decl,Option.map_some]
    congr 6 <;> funext x <;> nomatch x
  have args : Base.Arguments (rules g) Γ (p := 0) (b := 0) (c := 0) (d := 0)
      ⟨j,Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩ Fin.elim0 Fin.elim0 Fin.elim0 :=
    ⟨(fun i => nomatch i),(fun i => nomatch i),fun i => nomatch i⟩
  exact Base.conHas ok d args

theorem unitHas (ok : Holds g (.valid Γ)) : Holds g (.has Γ unitVal unitTy) :=
  preludeHas (i := unitCon) (j := unitName) ok rfl

theorem boolHas (ok : Holds g (.valid Γ)) (b : Bool) : Holds g (.has Γ (boolVal b) boolTy) :=
  preludeHas (i := boolCon b) (j := boolName) ok (by cases b <;> rfl)

theorem kindUnder (k : Holds g (.kind Γ s star)) (a : Holds g (.kind Γ A star)) :
    Holds g (.kind (.tm Γ A) s star) := by
  simpa only [Base.renameId] using kindRename k (validTm a) (fun _ => id) id (fun _ => rfl)

theorem writePreserves (h : Holds g (.has Γ (writeSTRef s A x y) B)) :
    Holds g (.has Γ (bindM s (stref s A) unitTy (setST s A x y)
      (lam (stref s A) (ret s unitTy unitVal))) B) := by
  obtain ⟨rfl,t,v,k,a⟩ := writeInv h
  have ref := kindRef k a
  have ok := validTm ref
  exact bindHas k ref (kindUnit (validOfKind k)) (setHas t v)
    (lamHas (retHas (kindUnder k ref) (kindUnit ok) (unitHas ok)))

variable {Γ : Env ops n 0 0} {x y : Tm ops n 0 0} {W : World ops}

theorem weakenTm (a : Holds g (.kind Γ A star)) (t : Holds g (.has Γ x B)) (p : plain W n x) :
    Holds g (.has (.tm Γ A) (subst tvar cvar (fun i => var i.castSucc) x) B) := by
  have ok := validTm a
  rw [← Base.substId B]
  refine termSubst t p ok ?_ (kindVar ok) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
  intro r l ts mem
  exact ⟨_,ts,mem,Nat.le_refl _,fun i => (Base.substId (ts i)).symm⟩

theorem updateHas {p} (which : p = Prim.modifySTRef ∨ p = Prim.modifySTRef')
    (h : Holds g (.has Γ (app (app (op2 p s A) x) y) B)) (px : plain W n x) (py : plain W n y)
    (before : Tm ops n 0 1 → Tm ops n 0 1 → Tm ops n 0 1)
    (seq : ∀ {u v}, Holds g (.has (.tm Γ A) u A) → Holds g (.has (.tm Γ A) v (st s unitTy)) →
       Holds g (.has (.tm Γ A) (before u v) (st s unitTy))) :
    Holds g (.has Γ (updateBody before s A x y) B) := by
  obtain ⟨rfl,t,f,k,a⟩ := modifyInv which h
  have arg := varHas (validTm a) (Fin.last 0)
  simp only [Env.terms,snoc_last] at arg
  have v := appHas (weakenTm a f py) arg
  exact bindHas k a (kindUnit (validOfKind k)) (readHas k a t)
    (lamHas (seq v (writeHas (kindUnder k a) (kindUnder a a) (weakenTm a t px) v)))

end Languages.SystemFC.WithST
