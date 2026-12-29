module

public import GSH.Mixed.Geom.BalancePivot
public import GSH.Mixed.Geom.Contacts

@[expose] public section

/-! Both possible right neighbors of a high departure give
the same completed-prefix construction. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

theorem HighMeeting.balance (high : HighMeeting K w n a b n₂) :
    Balance K w a (K.coord w b) := by
  have := high.long
  have := high.live
  rcases high_join high.phase (by omega) high.ordered high.pads high.left high.right with
    e|⟨l,r,B,q,parts⟩
  · subst b
    exact Balance.direct high.left high.right (by omega)
  obtain ⟨_,_,bare,short,low⟩ := high.coverR
  have coord := parts.seam (parts.protect bare short (by omega) (Nat.le_refl _))
  unfold Join.contact at coord
  have := K.scales
  have small := parts.chain.small
  unfold Group.Small at small
  exact Balance.pivot high.left parts.list.good (by omega) parts.first
    (r:=q.map Group.run++r) (l:=l) (by rw [parts.order,List.append_assoc];rfl) (by omega)

theorem Group.Receiver.balance (recv : Receiver K w Q) (inc : Incoming K w a)
    (route : Route P w l (Q.run::r) a (Q.first R) m) (fix : c+K.loss w .first l=a) :
    Balance K w a c := by
  cases route with
  | direct pos e => exact Balance.pivot inc recv.good recv.short e.symm pos fix
  | @middle X q pos chain _ _ _ first _ =>
    have := K.scales
    have small := chain.small
    unfold Group.Small at small
    exact Balance.pivot inc chain.good (by omega) first
      (r:=q.map Group.run++Q.run::r) (by rw [pos,List.append_assoc];rfl) fix

structure Departure (P : Pins K) (w : Word α) (t : Tape α M D g.d)
    (T : Action α M V) (n a c : Nat) : Prop where
  balance : Balance K w a c
  shape : PriorShape P w a
  guard : CoverLeft R w n a
  letters : MatchesAt R w t n a c
  clear : ∀ i, n+c<i+a → i+seamMargin K<c → (observed T R t i).2=none

theorem Group.Receiver.departure (recv : Receiver K w Q) (test : PriorShape P w a)
    (link : ToLow K w a Q) (guard : CoverLeft R w n a) (text : t=K.project w T y) :
    ∃ (Z : Panel K w T t) (c : Nat), Z.Actual y ∧ Z.run=Q.run ∧ Z.frame.kind≠.passive ∧
      Z.fromRight Q.x=(c:Int) ∧ Z.start≤c ∧ c+90*g.base≤Z.stop ∧ Departure P w t T n a c := by
  obtain ⟨l,r,m,route,enter,exit,cold⟩ := recv.route test link
  obtain ⟨Z,here,e,spot,lo,hi⟩ := recv.gap text route exit
  let c := a-K.loss w .first l
  unfold Join.contact at spot
  have fix : c+K.loss w .first l=a := by unfold c;omega
  refine ⟨Z,c,⟨_,_,here⟩,e,by rw [Z.bits.1,e];exact recv.active,by omega,by omega,by omega,
    recv.balance test.incoming route fix,test,guard,recv.view text route enter exit guard fix,?_⟩
  intro i before far
  apply Classical.byContradiction
  intro mark
  have := recv.sends text route test.incoming enter exit cold guard fix before
    (by omega) mark
  omega

theorem HighMeeting.departure (high : HighMeeting K w n a b n₂) (shape : PriorShape P w a)
    (test : RightTest P w b) (text : t=K.project w T y) :
    Departure P w t T n a (K.coord w b) := by
  refine ⟨high.balance,shape,⟨high.placed,high.coverL⟩,high.view text,?_⟩
  intro i lo hi
  have := high.long
  have := high.straight.fix n₂ (by omega) (Nat.le_refl _)
  have := Nat.mul_le_mul_right g.d (show 4≤1502*g.base by have := g.thick;omega)
  rw [high.unchanged shape test text (by omega) (by omega) (Or.inl hi)]

end
end GSH.Mixed.Geom
