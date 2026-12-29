module

public import GSH.Mixed.Geom.EarlyOffice
public import GSH.Later.Agreement
public import GSH.Later.Signs
public import GSH.Bridging.Settings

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
variable {F₀ : Almanac T R s code L (Incidence.Record D M V b Aux)}
    {table : Incidence.Record D M V b Aux → GSH.Intervals.Table s S}
    {ν : Int} {base l budget extra : Nat} {laws : Laws T}
    {ready : Geom.West.Ready S s (r.circuit N).step}

local notation "staff" => team F₀ (r.circuit N) table ν ready laws base
local notation "daily" => Dispatching.ledgerAt staff lamp clock.coarse h


theorem line_equipped (size : b≤L) : Equipped staff daily := by
  refine ⟨size,⟨lamp,clock.coarse,h,?_,rfl⟩,?_⟩
  · change h≤Bidding.horizon h
    have := clockPace h;omega
  · intro t t' j j' i i' late pos delay
    have v := late.retains pos delay (r.circuit N) table ν
    exact ⟨v.signal,v.amount,v.first,v.both,Later.signs v pos U⟩

theorem line_operating (size : b≤L) (low : p.L.k≤base) (high : p.L.k≤(p.L.H+1)/2)
    (storage : Storage p s.δ s.g) (weak : Bidding.horizon h+1≤p.hist)
    (reserve : p.hist≤p.L.k) (long : Bidding.horizon h+250≤p.L.R) :
    Operating staff daily := by
  refine ⟨laws,line_equipped size,?_,⟨low,high⟩,storage,weak,reserve,long⟩
  exact Archive.typed (prompt:=Dispatching.prompt staff) rfl

end
end GSH.Fixture
