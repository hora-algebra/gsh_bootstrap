module

public import GSH.PortWorld.Window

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


namespace Calibration.Phase
variable {ρ₀ : Founding.Roll D A M V (Material e.scale S k.ticks) k.cap e.early.d.toNat}
    {G₀ : Hot.Agenda T p (Highlights.Alphabet k e.scale k.cap) (Content p M V)
      (Publication p M V ρ₀.cap) (Founding.Reporting D M V) e.early.d.toNat}
    {φ : Calibration.Phase G₀ L μ area}
    {N' : φ.System (Vetting.Page U k.cap) c}
    {F₀ : Almanac T (φ.area.chart N' reserve letter) e.scale code L
      (Highlights.Alphabet k e.scale k.cap)}
    {laws : Laws T}
    {ready : Geom.West.Ready S e.scale e.early.step}
    {e₀ : Extended e}

local notation "staff" => team F₀ (φ.stage.circuit N') (fun x => Prod.fst (Incidence.Record.extra x))
    (Founding.gauge μ lamp) ready laws p.L.k
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h


theorem widened (φ : Calibration.Phase G₀ L μ area) (sizes : Founding.Sizes μ area L) :
    Founding.Sizes μ φ.area L :=
  ⟨sizes.extended,sizes.fits,sizes.width,sizes.initial,sizes.size,sizes.enough,sizes.range⟩

set_option maxHeartbeats 2500000 in
theorem launched (u : LedgerBounds p h Θ)
    (w : Windows N' code reserve (charges p h h (cost p h) 0))
    (setup : Founding.Setup μ C clock) (sizes : Founding.Sizes μ area L)
    (layout : F₀.P=e₀.grid)
    (last : Boundary.AtLast F₀) (fin : F₀.Final)
    (many : 9<c) :
    Settings (e₀.seated φ.area N' layout) (fun x => Prod.fst (Incidence.Record.extra x)) (Founding.gauge μ lamp) clock
      e.slack p.L.k h daily :=
  u.settings w setup sizes.size many layout last fin sizes.enough

end Calibration.Phase

end
end GSH.Fixture

