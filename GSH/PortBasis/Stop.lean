module

public import GSH.PortBasis.Fixed
public import GSH.PortStop.Receipt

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


theorem last_tail (laws : Laws T) (on : Through (x++y)) (lo : x.length≤j)
    (stop : j+1=(x++y).length) :
    Ordered T (x++y) x.length j=prod T y := by
  obtain ⟨u,a,k,l,h,_,_⟩ := on
  rw [h] at stop
  have n : j=u.length := by simpa using stop
  subst j
  conv => rhs; rw [←List.drop_left (l₁:=x) (l₂:=y)]
  rw [Ordered,h,List.take_left,List.drop_append_of_le_length lo,prod_append laws,prod_single laws]
  exact (laws.right _).symm

namespace PortIssue
variable (e : PortIssue J E S (x++y) a c i) (hard : c.kind.hard)
include e hard

theorem end_price (laws : Laws T) (claim : LocalBasis J S (x++y) a x.length i v₀) :
    J.balance S.past (x++y)=J.K.B.correct (T.act v₀ (prod T y)) (c.gain T) := by
  obtain ⟨point,last,lit⟩ := e.closes hard
  have payment := J.balance_exact lit e.opening point
  rw [payment,←show S.script (x++y)=attach S.past (x++y) from rfl,claim.amount]
  have past := e.at_stage.before e.mark e.finish.1
  rw [e.launch,e.finish.2.1] at past
  rw [past]
  have lo : i≤S.portAt (x++y) c := by
    rw [e.index,portAt,portAt];exact local_order _ _ e.opening.order
  have price := relative (x++y) laws claim.bound lo v₀
  rw [last_tail laws lit (Nat.le_trans claim.bound lo) last] at price
  exact congrArg (fun x => J.K.B.correct x (c.gain T)) price

theorem restored (laws : Laws T) (claim : LocalBasis J S (x++y) a x.length i v₀)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Archive.allows E S.start.past (S.script (x++y)) S.first a.output
      (E.announce (S.script (x++y)) a.output)) :
    S.resume J E x y v₀=c.gain T := by
  rw [unpaid (e.blocked hard enough typed pre) laws,e.end_price hard laws claim,levy,J.K.B.cancels]

end PortIssue

end Dossier
end
end GSH.Mixed.Cold

