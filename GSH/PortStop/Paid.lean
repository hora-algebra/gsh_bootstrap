module

public import GSH.PortStop.Blocked

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


theorem last_value (laws : Laws T) (on : Through t) (stop : j+1=t.length) :
    prod T (t.take j)=prod T t := by
  obtain ⟨x,a,k,y,rfl,_,_⟩ := on
  have l : j=x.length := by simpa using stop
  rw [l,List.take_left,prod_append laws,prod_single laws]
  exact (laws.right _).symm

namespace PortIssue
variable (e : PortIssue J E S t a c i) (hard : c.kind.hard)
include e hard

theorem correction (laws : Laws T) (claim : Balance J S t a i v₀) :
    J.balance S.past t=J.K.B.correct (T.act v₀ (prod T t)) (c.gain T) := by
  obtain ⟨point,last,lit⟩ := e.closes hard
  have payment := J.balance_exact lit e.opening point
  rw [payment,←show S.script t=attach S.past t from rfl,claim]
  have past := e.at_stage.before e.mark e.finish.1
  rw [e.launch,e.finish.2.1] at past
  rw [past]
  have lo : i≤S.portAt t c := by
    rw [e.index,portAt,portAt];exact local_order _ _ e.opening.order
  have price := applied t laws lo v₀
  rw [last_value laws lit last] at price
  exact congrArg (fun x => J.K.B.correct x (c.gain T)) price

theorem hard_paid (laws : Laws T) (claim : Balance J S t a i v₀)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Archive.allows E S.start.past (S.script t) S.first a.output
      (E.announce (S.script t) a.output)) :
    S.value J E t v₀=c.gain T := by
  rw [free_value (e.blocked hard enough typed pre),e.correction hard laws claim,levy,J.K.B.cancels]

open GSH.Bidding
variable {A₀ : Solicits p} {δ : Int}

theorem hard_u (laws : Laws T) (claim : Balance J S t a i v₀)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Earlier A₀ E (S.script t) S.start.past S.first a.output δ)
    (west : a.kind.left) (want : A₀.Wants (a.left-δ) a.saved.left) :
    S.value J E t v₀=c.gain T :=
  e.hard_paid hard laws claim enough typed (pre.opening typed e.valid e.opening west want)

end PortIssue

end Dossier
end
end GSH.Mixed.Cold

