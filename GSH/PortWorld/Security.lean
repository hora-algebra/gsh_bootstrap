module

public import GSH.PortWorld.Fee
public import GSH.Mixed.Geom.LedgerRates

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


namespace LedgerBounds

variable (u : LedgerBounds p h Θ)
include u

theorem high_space (e : Line C a) (spares : Beacon.Ports.required p≤n) :
    Bidding.Capacity p h n e.scale := by
  obtain ⟨_,x,y,z⟩ := small_high h
  have := u.history
  have := u.height
  have := u.plate
  exact ⟨by omega,by omega,⟨100000000000,Nat.le_refl _,by omega⟩,spares⟩

theorem high_time (bounds : Dossier.Bounds p schedule Θ η) :
    Opportunity.width h≤schedule.K ∧ 100*schedule.K≤10*p.L.H := by
  have := (small_high h).1
  have := u.history
  have := u.buffer
  have := u.height
  have := u.lifetime
  have := bounds.width
  have := schedule.slack
  have := bounds.room
  omega

theorem current : Bidding.horizon h≤Θ+1 := by
  have := u.history
  have := u.buffer
  omega

end LedgerBounds

theorem Line.small_lamp (e : Line C a) : lamp.Q≤e.scale.g := by
  change lamp.Q≤((e.early.d.toNat+1:Nat):Int)
  have := e.before
  have := lamp.look
  have := lamp.bp
  omega

end
end GSH.Fixture

