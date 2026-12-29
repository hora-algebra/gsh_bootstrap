module

public import GSH.PortWorld.Local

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


variable {Fields Post : Type} {Q : Inquiry (Geom.Symbol A M (Incidence.Record D M V b Aux)
    (ground N reserve).d) Fields V} {read : Q.Reader} {door : Interface read Post}

set_option maxHeartbeats 1800000 in
theorem LedgerBounds.high_setup (u : LedgerBounds p h Θ)
    (w : Windows N code reserve (charges p h h (cost p h) 0))
    (setup : Founding.Setup μ C clock) (sizes : Founding.Sizes μ area L)
    (layout : F₀.P=e₀.grid)
    (config : Settings (e₀.seated area N layout) table (Founding.gauge μ lamp) clock
      e.slack p.L.k h daily)
    (ok : HighGate.Interprets staff daily read door) (hv : Listed V)
    (many : 9<c)
    (bounds : Dossier.Bounds p schedule Θ η)
    (spares : Beacon.Ports.required p≤n)
    (size : L≤80*(ground N reserve).base) :
    HighGate.Campaign config read door schedule Θ η (cost p h) := by
  obtain ⟨_,_,_,_,tall,wide⟩ := cost_covers p h
  obtain ⟨timing,long⟩ := u.high_time bounds
  exact w.campaign setup sizes.size many layout config ok u.near u.spare hv tall u.fee
    bounds timing long size sizes.initial (u.ranks e) u.age (u.high_space e spares)
    u.retained wide

end
end GSH.Fixture

