module

public import GSH.Bidding.Speed
public import GSH.Mixed.Geom.MateSlot

@[expose] public section

/-! Cost of a pair of low incidences and cost of all positions
within a given number of blocks of either incidence. All
distances refer to the first gap inside the slot. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}

def pay (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  (F.line (Journal.erase w)).clock s.δ i

theorem pay_eq (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :
    (F.changed w).clock s.δ i=pay F w i := Journal.cost ..

theorem pay_near (ok : Almanac.permitted L w)
    (near : block (F.changed w) j≤block (F.changed w) i+h) :
    pay F w j≤pay F w i+100*(h*s.δ)+100*s.δ := by
  rw [←pay_eq,←pay_eq]
  exact (speed (F.measured _ ok) w).within near

theorem RawSlot.small (F : Almanac T R s C L (Record D M V b Aux))
    (ok : Tape.WellFormed L t) (pair : RawSlot L t a c) :
    bill F t a.output≤bill F t c.output ∧
      bill F t c.output≤bill F t a.output+150*s.δ := by
  refine ⟨(F.line t).ordered _ (Nat.sub_le_sub_right pair.ends.2.2 _),?_⟩
  rcases pair with ⟨_,rfl⟩|met
  · omega
  obtain ⟨u,f,v₁,h,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) met.1
  obtain ⟨u',f',v',k,st,e',_⟩ := Spot.installed (A:=F.actual _ ok) met.2.1
  have near := met.positions
  rw [←e,←e']
  have w := h.adjacent_cost k (by omega) (Nat.le_of_lt
    (Nat.lt_trans k.slot_before.2.1 k.slot_before.2.2))
  unfold Timeline.cost at w
  rw [show (F.actual t ok).stop=(F.actual t ok).line.bound from rfl] at w
  rw [capped] at w
  exact w

structure Nearby (P : Line) (h i x y : Nat) : Prop where
  left : block P x≤block P i+h
  right : block P i≤block P y+h

def short (h : Nat) := 10000*(h+10)
def spread (h : Nat) := 10000*(Opportunity.m0 h+10)
def horizon (h : Nat) := 10000000000*Opportunity.m0 h

theorem NearPay (ok : Almanac.permitted L w)
    (pair : RawSlot L (Journal.erase w) a c)
    (e : Nearby (F.changed w) h i a.output c.output) :
    distance (pay F w i) (bill F (Journal.erase w) a.output) ((short h-1000)*s.δ) ∧
    distance (pay F w i) (bill F (Journal.erase w) c.output) ((short h-1000)*s.δ) := by
  have same := pair.ends.1.label (F:=F) ok
  have same' := pair.ends.2.1.label (F:=F) ok
  have before := pay_near ok (i:=i) (j:=a.atSlot s) (F:=F) (h:=h) (by rw [same];exact e.left)
  have after := pay_near ok (i:=c.atSlot s) (j:=i) (F:=F) (h:=h) (by rw [same'];exact e.right)
  have enough := Nat.mul_le_mul_right s.δ (show 100*h+300≤short h-1000 by unfold short;omega)
  rw [Nat.add_mul,Nat.mul_assoc] at enough
  change bill F (Journal.erase w) a.output≤_ at before
  change _≤bill F (Journal.erase w) c.output+_+_ at after
  have := pair.small F ok
  unfold distance
  omega

end
end GSH.Bidding
