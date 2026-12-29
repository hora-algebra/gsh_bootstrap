module

public import GSH.PortWorld.Security
public import GSH.Mixed.Geom.LedgerReady

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Terminal GSH.Necklaces GSH.Dispatch
open GSH.Bridging Dossier
open scoped Classical
noncomputable section

variable {p : Param} {h Θ η n : Nat} {schedule : GSH.Control.Scales}

variable {A M V E Y Z : Type} {T : Action A M V}
    {U : Beacon.Tables p} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {lamp : Orbit.Lamp A} {a : Orbit.Factors lamp}
    {C : Equipment S D lamp.Q}
    {e : Line C a} {k : First e}
    {L : Nat} {code : Code A M}
    {r : Level k} {N : r.System Z c} {area : Area k}
    {reserve : Nat} {letter : A} {clock : Dispatch.Clock D a}
    {b : Nat} {Aux : Type} {μ : Products M}


variable {laws : Laws T}
    {F₀ : Almanac T (area.chart N reserve letter) e.scale code L (Incidence.Record D M V b Aux)}
    {table : Incidence.Record D M V b Aux → GSH.Intervals.Table e.scale S}
    {ready : Geom.West.Ready S e.scale e.early.step}
    {e₀ : Extended e}

local notation "staff" => team F₀ (r.circuit N) table (Founding.gauge μ lamp) ready laws p.L.k
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h


set_option maxHeartbeats 1600000 in
theorem LedgerBounds.low_setup (u : LedgerBounds p h Θ)
    (w : Windows N code reserve (charges p h h (cost p h) 0)) 
    (sizes : Founding.Sizes μ area L)
    (layout : F₀.P=e₀.grid)
    (config : Settings (e₀.seated area N layout) table (Founding.gauge μ lamp) clock
      e.slack p.L.k h daily)
    (wide : k.cap≤b) :
    Founding.LowSetup staff daily k.lens lamp clock.coarse h p.L.k := by
  exact HighGate.lowReady config rfl (e₀.lit k clock rfl layout wide sizes.width)
    (w.right staff clock) u.fast e.small_lamp (clockPace h) u.rates u.early
    (Nat.le_refl _) u.enough u.near

end
end GSH.Fixture

