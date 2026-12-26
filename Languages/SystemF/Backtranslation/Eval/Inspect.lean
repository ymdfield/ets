import Languages.SystemF.Backtranslation.Eval.Demand
import Languages.SystemF.Backtranslation.Eval.Outcome

/-! Evaluate the scrutinee. Once the reference representation is available, defer the read and
write bodies until it is passed to the selector. Only comparison extracts both addresses here. -/
namespace Languages.SystemF.WithST.NoStrict.Replay
open ETS ETS.Binding ST.Erased
local infixl:70 " ◃ " => Untyped.app
local notation "E" => WithFix.erase
variable {I : Type} {A : Locations I} {P Q : Family I 0} {x y e : Expr} {n k : Nat}

theorem match_read (known : Known A n) (safe : Safe .eval (n,readSTRef x))
    (p : Layout A (op .readSTRef) P) (q : Layout A x Q)
    (sm : Smaller k (Demand.size (readSTRef x))) :
    Match k A n (readSTRef x) (applied P Q) := by
  obtain ⟨ok,rfl⟩ := p.unop
  rw [lift_zero]
  let F : Demand.Frame .eval .eval := .inr .matchRead
  rcases sm known (@Safe.inside .eval .eval (n,x) F safe) q (by unfold readSTRef; rw [Demand.size_app]; omega)
    with ⟨l,t⟩ | ⟨m,v,le,s,b,h⟩
  · refine .inl ⟨l.under F,?_⟩
    rintro a _ ⟨_,y,rfl,u,rfl⟩
    obtain ⟨c,g,_⟩ := read_action y
    exact ((t u).arg c).before g
  obtain ⟨r,i,rfl⟩ := Safe.read (safe.after (s.under F)) b
  obtain ⟨R,ref,reach⟩ := h.location
  refine .inr ⟨m,_,le,(s.under F).trans (.cons (.root (.inr (.read m r i))) .refl),
    rfl,.read ref ?_⟩
  rintro a _ ⟨_,y,rfl,u,rfl⟩
  obtain ⟨z,st,t⟩ := reach u
  obtain ⟨c,g,w⟩ := read_action y
  refine ⟨z,t,?_⟩
  intro addr rd wr fields k
  exact (arg (arg (g.trans ((arg st c).trans (fields c))) _) k).trans (w _ _ _ k)

theorem match_write (known : Known A n) (safe : Safe .eval (n,writeSTRef e x))
    (p : Layout A (op .writeSTRef ◃ e) P) (q : Layout A x Q)
    (sm : Smaller k (Demand.size (writeSTRef e x))) :
    Match k A n (writeSTRef e x) (applied P Q) := by
  obtain ⟨_,_,b,l,rfl⟩ := p.unapp
  obtain ⟨ok,rfl⟩ := b.unop
  rw [lift_zero]
  let F : Demand.Frame .eval .eval := .inr (.matchWrite x)
  rcases sm known (@Safe.inside .eval .eval (n,e) F safe) l (by unfold writeSTRef; simp only [Demand.size_app]; omega)
    with ⟨l,t⟩ | ⟨m,v,le,s,b,h⟩
  · refine .inl ⟨l.under F,?_⟩
    rintro a _ ⟨_,z,⟨_,y,rfl,u,rfl⟩,_,rfl⟩
    obtain ⟨c,g,_⟩ := write_action y z
    exact ((t u).arg c).before g
  obtain ⟨r,i,rfl⟩ := Safe.write (safe.after (s.under F)) b
  obtain ⟨R,ref,reach⟩ := h.location
  refine .inr ⟨m,_,le,(s.under F).trans (.cons (.root (.inr (.write m r i x))) .refl),
    rfl,.write ref (q.mono Retired.extend) ?_⟩
  rintro a _ ⟨_,z,⟨_,y,rfl,u,rfl⟩,val,rfl⟩
  obtain ⟨w,st,t⟩ := reach u
  obtain ⟨c,g,d⟩ := write_action y z
  refine ⟨w,z,t,val,?_⟩
  intro addr rd wr fields k
  exact (arg (arg (g.trans ((arg st c).trans (fields c))) _) k).trans (d _ _ _ k)

private theorem fields_of {r i} (known : Known A n) (h : Outcome A x P (loc r i))
    {a y} (v : P a y) : Address i y := by
  obtain ⟨_,l,t⟩ := h.location
  obtain ⟨_,s,u⟩ := t v
  obtain ⟨_,_,_,num,f⟩ := l.address known u
  exact ⟨_,_,_,num,fun c => (arg s c).trans (f c)⟩

theorem match_compare (known : Known A n) (safe : Safe .eval (n,eqSTRef e x))
    (p : Layout A (op .eqSTRef ◃ e) P) (q : Layout A x Q)
    (sm : Smaller k (Demand.size (eqSTRef e x))) :
    Match k A n (eqSTRef e x) (applied P Q) := by
  obtain ⟨_,_,b,l,rfl⟩ := p.unapp
  obtain ⟨ok,rfl⟩ := b.unop
  rw [lift_zero]
  let F : Demand.Frame .eval .eval := .inr (.eqLeft x)
  rcases sm known (@Safe.inside .eval .eval (n,e) F safe) l (by unfold eqSTRef; simp only [Demand.size_app]; omega)
    with ⟨l,t⟩ | ⟨m,v,le,s,b,h⟩
  · refine .inl ⟨l.under F,?_⟩
    rintro a _ ⟨_,z,⟨_,y,rfl,u,rfl⟩,_,rfl⟩
    obtain ⟨c,g,_⟩ := compare_start y z
    exact ((t u).arg c).before g
  obtain ⟨r,i,rfl⟩ := Safe.left (safe.after (s.under F)) b
  let G : Demand.Frame .eval .eval := .inr (.eqRight r i)
  rcases sm (known.retired le) (@Safe.inside .eval .eval (m,x) G (safe.after (s.under F))) (q.mono Retired.extend)
    (by unfold eqSTRef; rw [Demand.size_app]; omega) with ⟨l,t⟩ | ⟨d,w,lt,u,c,g⟩
  · refine .inl ⟨(l.under G).before (s.under F),?_⟩
    rintro a _ ⟨_,z,⟨_,y,rfl,v,rfl⟩,w,rfl⟩
    obtain ⟨idx,rd,wr,_,f⟩ := fields_of (known.retired le) h v
    obtain ⟨c,g,b⟩ := compare_start y z
    obtain ⟨d,go,_⟩ := b idx rd wr
    exact ((t w).arg d).before (g.trans ((f c).trans go))
  have seq := (s.under F).trans (u.under G)
  obtain ⟨j,rfl⟩ := Safe.right (safe.after seq) c
  refine .inr ⟨d,_,Nat.le_trans le lt,seq.trans (.cons (.root (.inr (.compare d r i r j))) .refl),
    rfl,.bool ?_⟩
  rintro a _ ⟨_,z,⟨_,y,rfl,v,rfl⟩,w,rfl⟩
  obtain ⟨_,_,_,ni,f⟩ := fields_of (known.retired le) h v
  obtain ⟨_,_,_,nj,b⟩ := fields_of (Known.retired (known.retired le) lt) g w
  rw [beq_self_eq_true,Bool.true_and]
  exact compareRefs_spec f b ni nj

end Languages.SystemF.WithST.NoStrict.Replay
