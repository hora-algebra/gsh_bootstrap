module

public import GSH.Mixed.Geom.EarlyLight
public import GSH.Mixed.Geom.Reservation
public import GSH.Inscription.Signal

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


theorem Area.gauge (area : Area k) (N : r.System Z c) {ν : Int}
    (cover : ((area.τ+400)*lamp.Q.toNat:Nat)≤ν)
    (room : ν≤S.F.N) (apart : 2*ν+9≤G.δ) :
    Delivery.Gauge (r.circuit N) (area.control N reserve letter) ν :=
  ⟨cover,room,apart⟩


namespace Extended
variable (e₀ : Extended e)

include e₀

theorem limit : 4*(S.F.N.toNat+e.slack+1)<e.scale.g := by
  change 4*(S.F.N.toNat+e.slack+1)<e.early.d.toNat+1
  unfold Line.slack
  rw [e₀.angle]
  have := S.F.toFrame.positive
  have := e₀.high;omega

theorem tiny : e.slack≤e.scale.R := by
  change e.slack≤100*(e.early.d.toNat+1)
  have a := e₀.limit
  change 4*(S.F.N.toNat+e.slack+1)<e.early.d.toNat+1 at a
  omega

theorem allowance (area : Area k) (N : r.System Z c) (many : 9<c)
    (pad : (((area.τ+400)*lamp.Q.toNat:Nat):Int)≤G.pad)
    (ranks : Ranks p e.scale.δ e.scale.g)
    (age : p.L.d+100≤p.L.H) (cap : Bidding.Capacity p h n e.scale) :
    Startup.Allowance (r.circuit N) (area.control N reserve letter) e.scale h e.slack := by
  refine ⟨r.localClock N many,Int.le_of_eq e₀.band.symm,?_,e₀.limit,e₀.tiny,
    ranks,age,cap⟩
  change (((area.τ+400)*lamp.Q.toNat:Nat):Int)≤10000*G.pad
  omega

end Extended
end
end GSH.Fixture
