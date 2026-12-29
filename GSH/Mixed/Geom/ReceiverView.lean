module

public import GSH.Mixed.Geom.EarlierSlot

@[expose] public section

/-! Exact high-left to V displacement and the entire usable
terminal test on a positive motion. -/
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

namespace Group.Receiver
variable (recv : Receiver K w Q)
include recv

theorem placed (link : Route P w l (Q.run::r) a (Q.first R) m)
    (exit : (K.next w .first (l++m)).out≤Q.first R)
    (right : Z.Actual y) (e : Z.run=Q.run) :
    Z.fromRight Q.x=Join.contact K w l a ∧
    Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x+90*(g.base:Int)≤Z.stop := by
  have pos := link.join.order
  rw [←e] at pos
  have atZ := right.from_head pos
  have eq := link.join.receiver atZ e rfl
  rw [←e] at eq
  exact ⟨eq,recv.long e (by rw [atZ.fromPrior];exact exit)⟩

theorem retained (link : ToLow K w a Q) (test : PriorShape P w a)
    (right : Z.Actual y) (e : Z.run=Q.run) :
    Z.start≤Z.fromRight Q.x ∧ Z.fromRight Q.x+90*(g.base:Int)≤Z.stop := by
  obtain ⟨_,_,_,route,_,exit,_⟩ := recv.route test link
  exact (recv.placed route exit right e).2

theorem left_view (link : ToLow K w a Q) (shifted : Shifted P w a F)
    (guard : CoverLeft R w n a) (right : Z.Actual y) (e : Z.run=Q.run)
    (location : Z.fromRight Q.x=(c:Int)) (beginAt : n+c<i+a)
    (starts : F.lo+c≤i+a) :
    CleanRun T R t i (c-seamMargin K) F.q (atGap F a c) := by
  obtain ⟨l,r,m,route,enter,exit,cold⟩ := recv.route (.shifted shifted) link
  have spot := (recv.placed route exit right e).1
  unfold Join.contact at spot
  have fix : c+K.loss w .first l=a := by omega
  have pos := route.join.order
  rw [←e] at pos
  have text := (right.from_head pos).project
  have raw := recv.view text route enter exit guard fix
  refine ⟨shifted_least shifted.support.support.primitive _,shifted.support.small,?_⟩
  intro j west east
  have absent : (observed T R t j).2=none := by
    apply Classical.byContradiction
    intro mark
    have := recv.sends text route shifted.incoming enter exit cold guard fix
      (by omega) (by omega) mark
    omega
  apply Prod.ext _ absent
  rw [observed,signal_label]
  let x := j+a-c
  have range : n≤x ∧ x<a ∧ j+a=c+x ∧ F.lo≤x := by unfold x;omega
  have := shifted.live
  rw [raw x j range.1 range.2.1 range.2.2.1,
    shifted.support.support.letters _ (by omega) (by omega)]
  unfold atGap shift
  congr 1
  omega

end Group.Receiver
end
end GSH.Mixed.Geom
