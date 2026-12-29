module

public import GSH.Mixed.Geom.WireMeet
public import GSH.Mixed.Geom.ArriveHigh

@[expose] public section

/-! From the common assigned suffix to a canonical receiver
gap and the exact external control through the cut. -/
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

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}



open Settling
variable {ahead : Dispatch.Out p M V} {slack : Nat}

open GSH.Joining
variable {P : Type} {t₀ u₀ v₀ w₀ z₀ : Wire α M (Record D₀ M V b Aux) P g.d}
    {u₁ u₂ l₀ r₀₁ : Incidence.Program α M V D₀ b Aux g.d}
    {b₀ k₀ a₀ : Nat}

def wireLead (p : Param) := 345+leadCost p

theorem wireLead_eq (p : Param) (δ : Nat) :
    wireLead p*δ=447*δ+lead p δ := by
  rw [wireLead,Nat.add_mul,leadCost_eq]
  omega

structure Landed (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (v₀ w₀ : Wire α M (Record D₀ M V b Aux) P g.d)
    (j l l' : Nat) : Prop extends Arriving F v q S₁ t j l l' where
  outside : Wire.external v₀=Wire.external w₀
  unread : (cutSeal v₀).2=(cutSeal w₀).2

theorem on_wire
    (old : erase v=openedTape u₁ v₀) (new : erase (S₁.script t)=openedTape u₂ w₀)
    (a : Advance F v₀ z₀ u₁ i k) (b : Advance F w₀ z₀ u₂ i' k₀)
    (fin : F.Final) (last : Boundary.AtLast F) (start : S₁.first≤i'+k₀)
    (far : (F.line (erase v)).clock s.δ i+wireLead p*s.δ≤(F.line (erase v)).clock s.δ q)
    (live : q<F.stop (erase v)) :
    ∃ j, Landed F v q S₁ t v₀ w₀ j (i+k) (i'+k₀) := by
  obtain ⟨shared,outside,unread⟩ := a.pair b fin last
  have price := a.cost
  unfold Short at price
  rw [←old,←new] at shared
  rw [←old] at price
  rw [wireLead_eq] at far
  obtain ⟨j,arr⟩ := Arriving.of_late shared start (by omega) live
  exact ⟨j,arr,outside,unread⟩

namespace Landed
variable (h : Landed F v q S₁ t v₀ w₀ j (i+k) (i'+k))
include h

theorem shift (pay : q+i'=q'+i) : S₁.position t j=q' :=
  h.toArriving.offset pay

omit h in
theorem adjusted (done : Landed F v q S₁ t v₀ w₀ j (i+k) (i'+(l+k-a₀)))
    (past : a₀≤l+k)
    (pay : q+l+i'=q'+i+a₀) : S₁.position t j=q' := by
  have := done.eq
  omega

end Landed
end Dossier
end
end GSH.Mixed.Cold

