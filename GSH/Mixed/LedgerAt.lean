module

public import GSH.Mixed.Combined
public import GSH.Mixed.Message
public import GSH.Activity.Pilots
public import GSH.Bidding.Reach

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}


namespace Dispatching

theorem pilot_short (h : Nat) : 33+h≤GSH.Bidding.horizon h := by
  unfold GSH.Bidding.horizon GSH.Opportunity.m0
  have k := Nat.mul_le_mul_left (h+10) (show 1≤h+10 by omega)
  rw [Nat.mul_one] at k
  omega

def timesAt (p : Param) (h : Nat) : Hot.FrameTimes where
  near := h
  terminal := p.L.d+23
  mature := p.L.d+23+h+1
  delay := 23+2*GSH.Bidding.horizon h
  lag := by omega
  room := by omega

def ledgerAt (J : Dispatching F)
    (lamp : GSH.Orbit.Lamp α) (Z : D₀.E.Coarse lamp.k) (h : Nat) : Ledger F where
  voice := F.voices U J.prompt
  pilot := F.pilots (B:=lamp) Z h
  radius := GSH.Bidding.horizon h
  times := timesAt p h
  first := Nat.le_refl _
  wait := by
    change 33+h≤23+2*GSH.Bidding.horizon h
    have := pilot_short h
    omega

end Dispatching
end
end GSH.Mixed.Cold
