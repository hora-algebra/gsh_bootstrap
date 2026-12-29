module

public import GSH.PortCall.Settlement

@[expose] public section

set_option autoImplicit false
namespace GSH.Control.Episode

theorem barred {I : Type} {E : Episode I} {i j : I}
    (role : E.role i=.slot)
    (earlier : ∀ j, E.finish j<E.beginAt i → ¬E.near j i → E.past i j)
    (closing : E.block E.stop ≤ E.start i+E.T)
    (win : E.Wins j)
    (pending : E.beginAt i<E.hits j)
    (last : E.role j=.slot → E.beginAt j<E.beginAt i) :
    False := by
  have immature : E.role j=.visit → E.start i≤E.start j+E.K → False := by
    intro visit near
    have cut : E.hit j≤E.block E.stop := E.monotone win.inSegment
    have := win.mature visit
    have := E.large
    omega
  by_cases early : E.beginAt j<E.beginAt i
  · by_cases far : ¬E.near j i
    · have f := E.orient early far
      have predict := win.tests _ f pending far (fun h => by cases role.symm.trans h.1)
      exact E.opposed predict (earlier j f far)
    rcases Classical.byContradiction (p:=E.near j i) far with e|e
    · exact immature e.1 e.2.2.1
    cases role.symm.trans e.1
  have visit : E.role j=.visit := by
    cases r : E.role j with
    | visit => rfl
    | slot => exact False.elim (early (last r))
    | old =>
      by_cases same : E.beginAt i=E.beginAt j
      · have y := E.distinct same
        subst j;cases role.symm.trans r
      exact False.elim (E.first (show E.beginAt i<E.beginAt j by omega) r)
  exact immature visit (Nat.le_trans (E.monotone (Nat.le_of_not_gt early)) (Nat.le_add_right _ _))

end GSH.Control.Episode

namespace GSH.Mixed.Hot.Booklet
open GSH.Mixed.PacketSpec
variable {p : Param} {K Y V : Type} {A : FrameTimes}
    {T : Beacon.Tables p} {B : Booklet p K Y V} {i : Nat}

theorem accepted (past : B.Before A T i)
    (on : (B.notice i).present) (l : Nat)
    (early : (B.episode A T).finish l < (B.episode A T).beginAt i)
    (far : ¬(B.episode A T).near l i) :
    (B.episode A T).past i l := by
  intro predicts
  have v : (B.notice l).present := predicts.1
  have g : (B.notice l).last<i := issue_lt.mp early
  exact past _ v ⟨g,mt (B.hidden A T g).mpr far,(B.value A T v on).mp predicts⟩

end GSH.Mixed.Hot.Booklet

