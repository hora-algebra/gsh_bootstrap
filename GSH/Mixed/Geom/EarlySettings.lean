module

public import GSH.Mixed.Geom.EarlyCrew
public import GSH.Founding.Setup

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

theorem spread_ok (h : Nat) (wait : 2*(h+(23+2*Bidding.horizon h))≤p.L.H) :
    Bidding.spread h+500≤coverAt p+100 := by
  have pos : 0<Opportunity.m0 h := by
    have := clockPace h
    unfold Bidding.horizon at this
    omega
  unfold Bidding.horizon at wait
  unfold Bidding.spread coverAt
  omega

variable {μ : Products M} {base l budget extra : Nat} {laws : Laws T}
    {F₀ : Almanac T (area.chart N reserve letter) e.scale code L (Incidence.Record D M V b Aux)}
    {table : Incidence.Record D M V b Aux → GSH.Intervals.Table e.scale S}
    {ready : Geom.West.Ready S e.scale e.early.step}
    {e₀ : Extended e}

local notation "staff" => team F₀ (r.circuit N) table (Founding.gauge μ lamp) ready laws base
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h

theorem Windows.settings (w : Windows N code reserve (charges p h l budget extra))
    (setup : Founding.Setup μ C clock) (τ : area.τ=μ.depth lamp) (many : 9<c)
    (layout : F₀.P=e₀.grid) (last : Boundary.AtLast F₀) (fin : F₀.Final)
    (size : PortPack.Sized daily (l+3)) (op : Operating staff daily)
    (mature : 2*(p.L.d+23+h+1)≤p.L.H) (wait : 2*(h+(23+2*Bidding.horizon h))≤p.L.H) :
    Settings (e₀.seated area N layout) table (Founding.gauge μ lamp) clock
      e.slack base l daily := by
  have width : (((area.τ+400)*lamp.Q.toNat:Nat):Int)≤Founding.gauge μ lamp := by
    rw [τ];exact Int.le_refl _
  exact ⟨e₀.scheme area N layout many laws last fin,
    area.gauge N width setup.fits setup.apart,e₀.tiny,w.seam,w.viewed,w.book,
    spread_ok h wait,e.wide_angle,ready,size,rfl,rfl,rfl,op,mature,wait,by omega⟩

end
end GSH.Fixture
