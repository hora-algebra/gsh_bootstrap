module

public import GSH.PortWorld.Presence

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


variable (strong : φ.special)
local notation "ask₀" => policy φ (germ strong)
local notation "gate₀" => Handoff.gate (Wake.port L φ.step.read ask₀)

include strong in
set_option maxHeartbeats 5500000 in
theorem complete
    (u : LedgerBounds p h Θ)
    (bounds : Dossier.Bounds p schedule Θ η)
    (spares : Beacon.Ports.required p≤n)
    (w : Windows N' code reserve (charges p h h (cost p h) 0))
    (setup : Founding.Setup μ C clock) (sizes : Founding.Sizes μ area L)
    (layout : F₀.P=e₀.grid)
    (last : Boundary.AtLast F₀) (fin : F₀.Final)
    (many : 9<c) (floor : (L:Int)≤φ.stage.W)
    (valid : ρ₀.Valid staff daily h)
    (same : G₀=(Dispatching.press staff daily ρ₀.cap ρ₀.form).agenda)
    (hv : Listed V) (f : Defaults D M V) (μ₂ : Inscription.Labels C (Ink U M V × U.Point))
    (warm : HHSetup staff daily Θ → CanRejoin staff daily Θ) :
    Whole.Rooted T := by
  have plan := launched (laws:=laws) (ready:=ready) u w setup sizes layout last fin many
  have ok := valid.explained fin laws hv same φ.step.read ask₀
  have camp := u.high_setup w setup (widened φ sizes) layout plan ok hv many
    bounds spares (base_large N' reserve floor)
  have kit := u.low_setup w (widened φ sizes) layout plan (Nat.le_refl _)
  obtain ⟨x,y,z,ample,_⟩ := cost_covers p h
  exact bilateral strong camp valid same kit x y z u.current f μ₂ sizes.mature
    sizes.fits many ample (warm (u.HH plan.op fin hv))

end Calibration.Phase

end
end GSH.Fixture

