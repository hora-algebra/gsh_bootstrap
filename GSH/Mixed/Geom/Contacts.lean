module

public import GSH.Mixed.Geom.MixedDeparture

@[expose] public section

/-! Literal one-sided contact statements at the actual projected gap.
No parameter for the number of middle pad groups is needed. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

namespace Group

theorem Sender.present (send : Sender K w B) (test : RightTest P w b)
    (link : ToHigh K w B b) (guard : CoverRight R w b n₂) (text : t=K.project w T y) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.run=B.run ∧ U.frame.kind≠.passive ∧
      U.fromLeft B.y=(K.coord w b:Int) ∧
      U.start+90*g.base≤K.coord w b ∧ K.coord w b≤U.stop+3*g.d ∧
      Straight K w b n₂ ∧
      ∀ i, K.coord w b<i → i+4*g.d≤K.coord w n₂ →
        observed T R t i=(line R.letter w ((b:Int)+i-K.coord w b),none) := by
  obtain ⟨l,r,m,route⟩ := send.route test link
  have pos : K.runs w=l++B.run::(m++r) := by
    rw [route.join.order];simp [List.append_assoc]
  obtain ⟨U,here,e⟩ := Panel.at_list text pos
  have eq : U.fromLeft B.y=(K.coord w b:Int) := by
    rw [Panel.fromLeft,e,route.join.sender here send.good e rfl,send.spot route guard]
  have := send.long e
  exact ⟨U,⟨_,_,here⟩,e,by rw [U.bits.1,e];exact send.active,eq,by omega,by omega,
    send.strip route guard,fun _ => send.receipt route guard text⟩

theorem Receiver.present (recv : Receiver K w Q) (test : PriorShape P w a)
    (link : ToLow K w a Q) (guard : CoverLeft R w n a) (text : t=K.project w T y) :
    ∃ (Z : Panel K w T t) (c : Nat), Z.Actual y ∧ Z.run=Q.run ∧ Z.frame.kind≠.passive ∧
      Z.fromRight Q.x=(c:Int) ∧ Z.start≤c ∧ c+90*g.base≤Z.stop ∧
      MatchesAt R w t n a c ∧
      ∀ i, n+c<i+a → i+seamMargin K<c → (observed T R t i).2=none := by
  obtain ⟨l,r,m,route,enter,exit,cold⟩ := recv.route test link
  obtain ⟨Z,here,e,spot,lo,hi⟩ := recv.gap text route exit
  let c := a-K.loss w .first l
  unfold Join.contact at spot
  have fix : c+K.loss w .first l=a := by unfold c;omega
  refine ⟨Z,c,⟨_,_,here⟩,e,by rw [Z.bits.1,e];exact recv.active,by omega,by omega,by omega,
    recv.view text route enter exit guard fix,?_⟩
  intro i before far
  apply Classical.byContradiction
  intro mark
  have := recv.sends text route test.incoming enter exit cold guard fix before
    (by omega) mark
  omega

end Group
end
end GSH.Mixed.Geom
