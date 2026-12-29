module

public import GSH.PortRight.Stable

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

open GSH.Beacon

theorem Same.self (E : Ledger F) (t : Incidence.Program A M V D b Aux g.d) (i m : Nat) :
    Same E t t i m := ⟨fun _ h => h,fun _ h => ⟨h,rfl⟩⟩

theorem Same.window (fin : F.Final) (forward : Forward E)
    (ok : WellFormed L t) (wf : WellFormed L v)
    (inward : Inward F t v i r) (size : scope m+100≤r) : Same E t v i m := by
  obtain ⟨q,past,h,alive,_,site,_,price⟩ := inward
  exact kept fin forward ok wf past ⟨alive,site⟩ h
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _) price)

/-- One right instrument certified on a donor tape. -/
structure Prepared (E : Ledger F) (l : Nat)
    (t : Incidence.Program A M V D b Aux g.d) (i k : Nat)
    (ω : Incidence.Closing D M V) (π : LowPlan p M V) (price : V) : Prop where
  donor : WellFormed L t
  value : ω.packet.y=price
  plan : ω.packet.plan=π
  ready : ∀ {w : Journal A M (Record D M V b Aux) g.d} {c} {δ : Int},
    Later E w t c.output i (budget p l E.radius) δ →
    c.right=(i:Int)+k+δ → c.saved.right=ω → ReadyV E l w c

/-- Orthogonal immediate hard observer update. -/
structure Adjustment (D : GSH.Beacon.Ports U n) (M V : Type) where
  apply : Incidence.Closing D M V → Incidence.Closing D M V
  packet : ∀ ω, (apply ω).packet=ω.packet
  gives : ∀ {A₁ : Solicits p} {δ : Int} {ω : Incidence.Closing D M V},
    A₁.Gives δ ω → A₁.Gives δ (apply ω)

theorem issue (size : Sized E l) (ok : WellFormed L t)
    (i k : Nat) (π : LowPlan p M V) (price : V) (ch : Adjustment D M V) :
    ∃ ω : Incidence.Closing D M V, Prepared E l t i k (ch.apply ω) π price := by
  obtain ⟨ω,eq,v,ready⟩ := size.output ok i 0 ((i:Int)+k) price π
  refine ⟨ω,ok,by rw [ch.packet,eq],by rw [ch.packet,v],?_⟩
  intro w c δ supply coord saved
  obtain ⟨A₁,e,g⟩ := ready _ _ _ supply
  exact ⟨_,_,e,by rw [saved,coord];exact ch.gives g⟩


end PortRight
end
end GSH.Mixed.Cold

