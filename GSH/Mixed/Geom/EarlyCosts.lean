module

public import GSH.Mixed.Geom.EarlyReserve
public import GSH.Mixed.Geom.SectorRange
public import GSH.Bridging.Team
public import GSH.Mixed.LedgerAt
public import GSH.PortRight.Cover

@[expose] public section

/-! Uniform bounds independent of the agenda and the eventual
raw width. They use only the numerical times of the ledger. -/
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

def portCost (p : Param) (h l : Nat) :=
  let extra := duration p+(Dispatching.timesAt p h).terminal+23+2*Bidding.horizon h+(33+h)
  (100*p.L.d+2+100*(extra+1))+(PortPack.scope (PortPack.budget p l (Bidding.horizon h))+100)

def charges (p : Param) (h l budget extra : Nat) :=
  coverAt p+100+345+budget+windowNeeded p h (Dispatching.timesAt p h).terminal extra+
    portCost p h l

namespace Windows
variable {l budget extra : Nat}
    (w : Windows N code reserve (charges p h l budget extra))
include w

theorem book : inwardSpace e.scale (ground N reserve) code (coverAt p+100) :=
  w.inward (by unfold charges;omega)

theorem wire : inwardSpace e.scale (ground N reserve) code (0+345) :=
  w.inward (by unfold charges;omega)

theorem full : inwardSpace e.scale (ground N reserve) code budget :=
  w.inward (by unfold charges;omega)

theorem scan : inwardSpace e.scale (ground N reserve) code
    (windowNeeded p h (Dispatching.timesAt p h).terminal extra) :=
  w.inward (by unfold charges;omega)

theorem ports : inwardSpace e.scale (ground N reserve) code
    (PortPack.scope (PortPack.budget p l (Bidding.horizon h))) :=
  w.inward (by unfold charges portCost;dsimp;omega)

theorem right {raw : Raw A (ground N reserve)}
    {F : Almanac T raw e.scale code L (Incidence.Record D M V b Aux)}
    (J : Dispatching F) (clock : Dispatch.Clock D a) :
    inwardSpace e.scale (ground N reserve) code
      (PortRight.cost (J.ledgerAt lamp clock.coarse h) l) := by
  change inwardSpace _ _ _ (portCost p h l)
  exact w.inward (by unfold charges;omega)

end Windows
end
end GSH.Fixture
