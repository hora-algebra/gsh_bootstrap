module

public import GSH.PortRight.Extend

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

def capAt (F : Almanac T R s C L (Record D M V b Aux))
    (u₀ t : Incidence.Program A M V D b Aux g.d) (k : Nat) :=
  (F.line (u₀++t)).chart.step (headAt u₀+Tape.prospect s k t) p.L.d

/-- Budget measured from the actual donor delimiter on the right. -/
def cost (E : Ledger F) (l : Nat) :=
  (100*p.L.d+2+preserve E)+(scope (budget p l E.radius)+100)

theorem coverCap (kmax : k≤3*g.d)
    (ok : WellFormed L (u₀++t))
    (inward : Inward F (u₀++t) u (headAt u₀) r)
    (size : 100*p.L.d+2+i≤r) :
    capAt F u₀ t k < F.stop (u₀++t) ∧
    ∀ q, q≤capAt F u₀ t k → Inward F (u₀++t) u q i := by
  obtain ⟨h,past,old,live,live',site,site',price⟩ := inward
  let a := headAt u₀+Tape.prospect s k t
  let P := F.line (u₀++t)
  change h<P.bound at live
  have z := F.space.facts
  have := F.space.large
  have early : a≤headAt u₀+2*s.δ := by unfold a Tape.prospect;omega
  have cheap : P.clock s.δ a≤P.clock s.δ (headAt u₀)+2*s.δ := by
    have := P.at_most s.δ (show headAt u₀≤a by unfold a;omega)
    omega
  have amount := Nat.mul_le_mul_right s.δ size
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 100] at amount
  have open₀ : P.clock s.δ a+100*(p.L.d*s.δ)+i*s.δ<P.clock s.δ h := by
    change P.clock s.δ _+_<P.clock s.δ _ at price
    omega
  have h₀ : a<h := Nat.lt_of_not_ge fun bad => by
    have := P.ordered s.δ bad
    omega
  have b : a<P.bound := Nat.lt_trans h₀ live
  have fixed := (F.measured _ ok).interval_high (n:=p.L.d) b
  change P.clock s.δ (min (capAt F u₀ t k) P.bound)≤P.clock s.δ a+_ at fixed
  have earlier : capAt F u₀ t k<h := by
    apply Nat.lt_of_not_ge
    intro late
    have := P.ordered s.δ (Nat.le_min.mpr ⟨late,Nat.le_of_lt live⟩)
    omega
  have accept : capAt F u₀ t k < P.bound := Nat.lt_trans earlier live
  rw [Nat.min_eq_left (Nat.le_of_lt accept)] at fixed
  refine ⟨accept,fun j le => ⟨h,past,Nat.lt_of_le_of_lt le earlier,live,live',site,site',?_⟩⟩
  change P.clock s.δ _+_<P.clock s.δ _
  have := P.ordered s.δ le
  omega


end PortRight
end
end GSH.Mixed.Cold

