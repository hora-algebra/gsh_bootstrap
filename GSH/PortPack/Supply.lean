module

public import GSH.PortPack.Apply

@[expose] public section

/-! One fixed low name works simultaneously for all completions
appearing in its specified geometric direction. -/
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


namespace PortPack

open GSH.Beacon
structure Sized (E : Ledger F) (l : Nat) : Prop where
  fin : F.Final
  bound : ∃ k, s.δ≤k*s.g ∧ reserve p (budget p l E.radius) k≤p.B

namespace Sized
variable (e : Sized E l)
include e

theorem enough (ok : WellFormed L t) (i : Nat)
    (h : Replacement p) (r : Nat) (δ : Int) :
    (array E t (budget p l E.radius) i h r δ).Limited := by
  obtain ⟨k,r₀,u⟩ := e.bound
  exact limited E e.fin ok r₀ u i h r δ

theorem input (ok : WellFormed L t) (k : Nat) (h : Replacement p) (r : Nat)
    (δ α : Int) (claim : V) :
    ∃ o : Opening D V, o.claim=claim ∧
      ∀ w i, Prior E w t r i k (budget p l E.radius) →
        ∃ A₀ : Solicits p, West A₀ E w h r i (budget p l E.radius) δ ∧
          A₀.Wants (α-δ) o := by
  have small := e.enough ok k h r δ
  obtain ⟨o,eq,wanted⟩ := Solicits.input _ D small (α-δ) claim
  exact ⟨o,eq,fun _ _ read => ⟨_,read.use h δ,wanted⟩⟩

theorem output (ok : WellFormed L t) (k : Nat) (δ β : Int)
    (price : V) (plan : LowPlan p M V) :
    ∃ o : Closing D M V, o.packet.y=price ∧ o.packet.plan=plan ∧
      ∀ w i Δ, Later E w t i k (budget p l E.radius) Δ →
        ∃ A₁ : Solicits p, East A₁ E w i (budget p l E.radius) (Δ+δ) ∧
          A₁.Gives (β+Δ-(Δ+δ)) o := by
  have small := e.enough ok k (vacant p) 0 δ
  obtain ⟨o,eq,p₀,chosen⟩ := Solicits.output _ D small (β-δ) price plan
  exact ⟨o,eq,p₀,fun _ _ Δ read =>
    ⟨_,read.use (vacant p) 0 δ,by rw [show β+Δ-(Δ+δ)=β-δ by omega];exact chosen⟩⟩

end Sized

end PortPack

end
end GSH.Mixed.Cold

