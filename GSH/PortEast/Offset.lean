module

public import GSH.PortEast.Arrivals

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

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortPack

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}
variable {a' z' : PortRef A M V D b Aux g.d} {i' j' k' : Nat}

namespace Landing

theorem offset (late : Late F (erase w) t l k)
    (pending : Cold.Pending w r) (early : r≤a.output)
    (known : a.Known L (erase w)) (low : l≤a.output+10*g.d)
    (small : pay F w a.output≤pay F w l+500*s.δ) :
    Landing F w t r a.output l k := by
  refine ⟨late,pending,early,low,small,?_⟩
  intro z seen order
  have := known.apart seen order
  have := seen.long
  have := F.space.facts
  omega

theorem same (late : Late F (erase w) t i k)
    (pending : Cold.Pending w r) (early : r≤i) :
    Landing F w t r i i k :=
  ⟨late,pending,early,by omega,by omega,fun _ _ a => a⟩

theorem exact (kit : Equipped J E) (room : 3≤E.times.near)
    (late : Late F (erase w) t i k)
    (pending : Cold.Pending w r) (early : r≤i) (m : Nat) :
    Later E w t i k m ((i:Int)-k) :=
  (same late pending early).from_late kit room m

end Landing

end PortPack

end
end GSH.Mixed.Cold

