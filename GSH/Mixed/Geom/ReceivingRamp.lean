module

public import GSH.Mixed.Geom.ReceiverView

@[expose] public section

/-! The nonintervention conclusion of §18.5 on genuine
high-left to V contacts. The actual incoming visit is used,
without assuming that its nominal proposal wins. -/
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
variable (recv : Receiver K w Q) {W : Panel K w T A.text}
    (link : ToLow K w a Q) (right : W.Actual y) (e : W.run=Q.run)
    (large : L≤80*g.base) (site : A.line.site j) (live : j<A.stop)
    (located : (j:Int)+a=W.fromRight Q.x+i)
    (west : i≤a)
include recv link right e large site live located west

theorem direct_ramp (test : PriorShape P w a) (near : a≤i+200*s.R) :
    Ramp A j W.left W.frame W.rest := by
  have := recv.retained link test right e
  have active : W.frame.kind≠.passive := by rw [W.bits.1,e];exact recv.active
  apply (W.installed (A:=A) rfl large active).direct site live
  · change j≤W.stop
    omega
  change W.start≤j+200*s.R
  omega

theorem positive_ramp (shifted : Shifted P w a F) (guard : CoverLeft R w n a)
    (earlier : n≤i) (onset : F.lo≤i+100*s.R) (tiny : seamMargin K≤s.R) :
    Ramp A j W.left W.frame W.rest := by
  obtain ⟨l,r,m,route,_,exit,cold⟩ := recv.route (.shifted shifted) link
  obtain ⟨pos,within,remains⟩ := recv.placed route exit right e
  unfold Join.contact at pos
  let c := (W.fromRight Q.x).toNat
  have spot : W.fromRight Q.x=(c:Int) := by unfold c;omega
  have active : W.frame.kind≠.passive := by rw [W.bits.1,e];exact recv.active
  have installed := W.installed (A:=A) rfl large active
  have := A.space.facts
  have := A.space.large
  refine ⟨installed,site,live,show j≤W.stop from by omega,?_,?_⟩
  · intro k act before
    obtain ⟨kind,d,item,r',out,nonempty⟩ := act
    have ord := route.join.order
    rw [←e] at ord
    obtain ⟨U,left,atU,kindAt,_,_,_⟩ := Panel.at_out (right.from_head ord).project out
    have valid : U.frame.kind≠.passive := by rw [←kindAt];exact nonempty
    change k<W.stop at before
    have := recv.margin route cold guard shifted left right e valid (by omega)
    omega
  apply Approach.pure c tiny (show W.start≤c from by omega)
  exact (recv.left_view (i:=j+200*s.R) link shifted guard right e spot
    (by omega) (by omega)).low A.space.align

end Group.Receiver
end
end GSH.Mixed.Geom
