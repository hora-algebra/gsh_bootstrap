module

public import GSH.Mixed.Geom.EarlyRange
public import GSH.Calibration.Order

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Mix.Tiles GSH.Terminal GSH.Necklaces GSH.Dispatch
open scoped Classical
noncomputable section

variable {A M V E J H Y Z : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {lamp : Orbit.Lamp A} {a : Orbit.Factors lamp}
    {C : Equipment S D lamp.Q}
    {e : Line C a} {k : First e}
    {L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
    {R : Raw A g} {code : Code A M}
    {F : Almanac T R s code L Y}

variable {r : Level k} {N : r.System Z c} {area : Area k}
    {reserve : Nat} {letter : A} {clock : Dispatch.Clock D a}
    {b h : Nat} {Aux : Type}


open Bridging Relocation Dossier

theorem base_large (N : r.System Z c) (reserve : Nat) (late : (L:Int)≤r.W) :
    L≤80*(ground N reserve).base := by
  have := Calibration.base N reserve (Nat.dvd_refl r.W.toNat)
  omega

namespace Windows
variable {l budget extra : Nat}
    (w : Windows N code reserve (charges p h l budget extra))
include w

theorem fresh {raw : Raw A (ground N reserve)}
    {F : Almanac T raw e.scale code L (Incidence.Record D M V b Aux)}
    (J : Dispatching F) (clock : Dispatch.Clock D a) :
    inwardSpace e.scale (ground N reserve) code
      (110*p.L.H+preserve (J.ledgerAt lamp clock.coarse h)) := by
  refine w.inward ?_
  change 110*p.L.H+100*((duration p+(Dispatching.timesAt p h).terminal+23+
    2*Bidding.horizon h+(33+h))+1)≤_
  unfold charges portCost PortPack.scope PortPack.budget capacity
  dsimp
  omega

theorem support : inwardSpace e.scale (ground N reserve) code 400 :=
  w.inward (by unfold charges;omega)

end Windows
end
end GSH.Fixture
