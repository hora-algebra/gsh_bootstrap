module

public import GSH.Mixed.Geom.LedgerRates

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

variable {μ : Products M} {base l budget extra : Nat} {laws : Laws T}
    {F₀ : Almanac T (area.chart N reserve letter) e.scale code L (Incidence.Record D M V b Aux)}
    {table : Incidence.Record D M V b Aux → GSH.Intervals.Table e.scale S}
    {ready : Geom.West.Ready S e.scale e.early.step}
    {e₀ : Extended e}

local notation "staff" => team F₀ (r.circuit N) table (Founding.gauge μ lamp) ready laws p.L.k
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h


namespace LedgerBounds
variable {Θ : Nat} (u : LedgerBounds p h Θ)
include u

theorem op (size : b≤L) : Operating staff daily :=
  line_operating size (Nat.le_refl _) u.high (u.storage e) u.weak u.hold u.radius

theorem settings (w : Windows N code reserve (charges p h h budget 0))
    (setup : Founding.Setup μ C clock) (τ : area.τ=μ.depth lamp) (many : 9<c)
    (layout : F₀.P=e₀.grid) (last : Boundary.AtLast F₀) (fin : F₀.Final)
    (size : b≤L) :
    Settings (e₀.seated area N layout) table (Founding.gauge μ lamp) clock
      e.slack p.L.k h daily :=
  w.settings setup τ many layout last fin (u.sized fin (Nat.le_refl _)) (u.op size)
    u.mature u.wait

end LedgerBounds
end
end GSH.Fixture
