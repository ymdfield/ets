import Init

/-! 局所的な菱形性から推移閉包の合流性を導く。反射的な一歩を許す場合には
零歩も `TransGen.single` で扱える。 -/
namespace ETS
open Relation

theorem diamond_transGen {α : Type} {r : α → α → Prop}
    (diamond : ∀ ⦃a b c⦄, r a b → r a c → ∃ d, r b d ∧ r c d)
    {a b c} (ab : TransGen r a b) (ac : TransGen r a c) :
    ∃ d, TransGen r b d ∧ TransGen r c d := by
  have strip : ∀ ⦃x y z⦄, r x y → TransGen r x z → ∃ w, TransGen r y w ∧ r z w := by
    intro x y z xy xz
    induction xz with
    | single h =>
      obtain ⟨w,yw,zw⟩ := diamond xy h
      exact ⟨w,.single yw,zw⟩
    | tail _ h ih =>
      obtain ⟨w,yw,zw⟩ := ih
      obtain ⟨v,wv,uv⟩ := diamond zw h
      exact ⟨v,.tail yw wv,uv⟩
  induction ab with
  | single h =>
    obtain ⟨w,bw,cw⟩ := strip h ac
    exact ⟨w,bw,.single cw⟩
  | tail _ h ih =>
    obtain ⟨w,bw,cw⟩ := ih
    obtain ⟨v,uv,wv⟩ := strip h bw
    exact ⟨v,uv,.tail cw wv⟩

end ETS
