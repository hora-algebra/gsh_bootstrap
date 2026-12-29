module

public import GSH.Mixed.Geom.EarlySettings
public import GSH.HighGate.Slate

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

local notation "staff" => team F₀ (r.circuit N) table (Founding.gauge μ lamp) ready laws base
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h


variable {Fields Post : Type} {Q : Inquiry (Geom.Symbol A M (Incidence.Record D M V b Aux)
    (ground N reserve).d) Fields V} {read : Q.Reader} {door : Interface read Post}
    {Θ η : Nat} {s₀ : GSH.Control.Scales}

theorem Windows.campaign (w : Windows N code reserve (charges p h l budget 0))
    (setup : Founding.Setup μ C clock) (τ : area.τ=μ.depth lamp) (many : 9<c)
    (layout : F₀.P=e₀.grid)
    (config : Settings (e₀.seated area N layout) table (Founding.gauge μ lamp) clock
      e.slack base l daily)
    (ok : HighGate.Interprets staff daily read door) (large : 10^6≤h)
    (spare : Θ+(h+(23+2*Bidding.horizon h))≤p.L.k) (hv : Listed V)
    (tall : 110*p.L.H+202≤budget) (fee : 245+wireLead p≤100*p.L.H)
    (bounds : Bounds p s₀ Θ η) (timing : Opportunity.width h≤s₀.K)
    (long : 100*s₀.K≤10*p.L.H) (size : L≤80*(ground N reserve).base)
    (initial : area.pre=e.scale.δ)
    (ranks : Ranks p e.scale.δ e.scale.g) (age : p.L.d+100≤p.L.H)
    (cap : Bidding.Capacity p h n e.scale) (history : p.hist≤p.L.H)
    (wide : Beacon.reach h+202≤budget) :
    HighGate.Campaign config read door s₀ Θ η budget := by
  have width : (((area.τ+400)*lamp.Q.toNat:Nat):Int)=Founding.gauge μ lamp := by
    rw [τ];rfl
  refine ⟨⟨ok,large,spare,hv,w.full,?_,w.fresh staff clock,fee⟩,?_,setup.tune,e.number,
    e₀.allowance area N many ?_ ranks age cap,history,wide,tall⟩
  · omega
  · exact w.high area staff clock bounds timing long size (by rw [width];exact setup.fits) initial
  · rw [width];exact setup.cover

end
end GSH.Fixture
