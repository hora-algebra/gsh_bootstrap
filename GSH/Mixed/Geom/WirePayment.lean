module

public import GSH.Mixed.Geom.WireBoth
public import GSH.Mixed.Geom.WireRestart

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

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d}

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
variable {ls ts : Incidence.Program α M V D₀ b Aux g.d}
    {msg : HName p} {n₀ : Nat}

namespace Landed
variable (h : Labels.Assigned F Prod.fst ls ts t₀ u₀ z₀ i j k n₀)
    (fin : F.Final) (last : Boundary.AtLast F)
    (old : erase v=openedTape u₁ v₀) (new : erase (S₁.script t)=openedTape u₂ w₀)
    (prior : Earlier L t₀ v₀ u₁ i i')
    (ready : Recipient F (erase v) i' q ahead post slack)
    (open₀ : (F.line (erase v)).pick (gate s ahead i')<F.stop (erase v))
    (long : wireLead p≤5*((p.L.H+1)/2))


include h fin last old new prior ready open₀ long

theorem restart (receiving : Anchor F u₀ w₀ u₂ j a₀)
    (early : S₁.first≤headAt u₂) (near : j≤a₀+3*g.d)
    (fresh : headAt u₂≤r)
    (named : msg.applies (F.line (erase (S₁.script t))) s.δ r q')
    (pay : q+j+headAt u₂=q'+i'+a₀) :
    ∃ x, S₁.position t x=q' ∧ Landed F v q S₁ t v₀ w₀ x (i'+k) (headAt u₂+(j+k-a₀)) := by
  obtain ⟨x,d⟩ := anchor h fin last old new prior ready open₀ long receiving early
    (by have:=F.space.facts;have:=F.space.large;omega) named
  exact ⟨x,d.adjusted (Nat.le_of_lt (receiving.after h.receiver (by decide))) pay,d⟩

theorem direct (receiving : Earlier L u₀ w₀ u₂ j j')
    (early : S₁.first≤j') (after : j'≤r)
    (named : msg.applies (F.line (erase (S₁.script t))) s.δ r q')
    (pay : q+j'=q'+i') :
    ∃ x, S₁.position t x=q' ∧ Landed F v q S₁ t v₀ w₀ x (i'+k) (j'+k) := by
  obtain ⟨x,d⟩ := high h fin last old new prior ready open₀ long receiving early after named
  exact ⟨x,d.shift pay,d⟩

end Landed
end Dossier
end
end GSH.Mixed.Cold

