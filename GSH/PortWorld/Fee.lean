module

public import GSH.Mixed.Geom.EarlyCampaign
public import GSH.PortRun.Bilateral

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Geom GSH.Mixed.Cold
open GSH.Avoider GSH.Terminal GSH.Necklaces GSH.Dispatch
open GSH.Bridging Dossier
open scoped Classical
noncomputable section

variable {p : Param} {h Θ η n : Nat} {schedule : GSH.Control.Scales}


/-- Enough room for all high windows, irrespective of the future reserve. -/
def cost (p : Param) (h : Nat) :=
  3000*p.L.H+2300+1002202+Beacon.reach h+Bidding.spread h+
  100*(p.L.d+23+2*Bidding.horizon h+12000+1)

theorem cost_covers (p : Param) (h : Nat) :
    Bidding.spread h+2202≤cost p h ∧ 3000*p.L.H+2300≤cost p h ∧
    1002202≤cost p h ∧ 100*(p.L.d+23+2*Bidding.horizon h+12000+1)+202≤cost p h ∧
    110*p.L.H+202≤cost p h ∧ Beacon.reach h+202≤cost p h := by
  unfold cost
  omega

theorem small_high (h : Nat) :
    Opportunity.width h≤Bidding.horizon h ∧
    Opportunity.radius h<Bidding.horizon h ∧
    Bidding.Screen.cap h≤Bidding.horizon h ∧
    2*((Bidding.short h+200)*100000000000)+1≤100*Bidding.horizon h*100000000000 := by
  have sq := Nat.mul_le_mul_left (h+10) (show 1 ≤ h+10 by omega)
  rw [Nat.mul_one] at sq
  unfold Bidding.Screen.cap Bidding.short Bidding.horizon Opportunity.radius
    Opportunity.width Opportunity.m0
  omega

end
end GSH.Fixture

