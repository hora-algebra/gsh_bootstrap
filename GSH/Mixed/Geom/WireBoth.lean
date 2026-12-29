module

public import GSH.Mixed.Geom.WireLanding
public import GSH.Mixed.Geom.WindowNew

@[expose] public section

/-! Assigned donor to either of two actual starts. The second
arm may have a new origin replacing a hard declaration, even
when its original physical cut was inside that declaration. -/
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


theorem forward_cost
    (ready : Recipient F (erase v) i' q ahead post slack)
    (open₀ : (F.line (erase v)).pick (gate s ahead i')<F.stop (erase v))
    (long : wireLead p≤5*((p.L.H+1)/2))
    (ok : Almanac.permitted L v) :
    q<F.stop (erase v) ∧
    (F.line (erase v)).clock s.δ i'+wireLead p*s.δ≤(F.line (erase v)).clock s.δ q := by
  obtain ⟨live,far⟩ := ready.charge ok open₀
  have := Nat.mul_le_mul_right s.δ long
  rw [Nat.mul_assoc 5] at this
  exact ⟨live.1,by omega⟩

theorem send
    (h : Labels.Assigned F Prod.fst ls ts t₀ u₀ z₀ i j k n₀)
    (fin : F.Final)
    (old : erase v=openedTape u₁ v₀)
    (prior : Earlier L t₀ v₀ u₁ i i')
    (ready : Recipient F (erase v) i' q ahead post slack)
    (open₀ : (F.line (erase v)).pick (gate s ahead i')<F.stop (erase v))
    (long : wireLead p≤5*((p.L.H+1)/2)) :
    Advance F v₀ z₀ u₁ i' k ∧ q<F.stop (erase v) ∧
      (F.line (erase v)).clock s.δ i'+wireLead p*s.δ≤(F.line (erase v)).clock s.δ q := by
  have good : Almanac.permitted L v := by unfold Almanac.permitted;rw [old];exact prior.segment.1
  have result := forward_cost ready open₀ long good
  refine ⟨h.forward (q:=q) fin prior ?_,result⟩
  rw [←old]
  have p₀ := result.2
  rw [wireLead_eq] at p₀
  unfold lead at p₀
  omega

include h fin last old new prior ready open₀ long

theorem high (receiving : Earlier L u₀ w₀ u₂ j j')
    (early : S₁.first≤j') (after : j'≤r)
    (named : msg.applies (F.line (erase (S₁.script t))) s.δ r q') :
    ∃ x, Landed F v q S₁ t v₀ w₀ x (i'+k) (j'+k) := by
  obtain ⟨sender,live,cost⟩ := send h fin old prior ready open₀ long
  have within : WellFormed L (erase (S₁.script t)) := by rw [new];exact receiving.segment.1
  have charge := (due_minimum named (F.measured _ within)).2
  have span : (F.line (openedTape u₂ w₀)).clock s.δ j'+449*s.δ≤
      (F.line (openedTape u₂ w₀)).clock s.δ q' := by
    rw [←new]
    have := (F.line (erase (S₁.script t))).ordered s.δ after
    have := Nat.mul_le_mul_right s.δ long
    rw [wireLead_eq,Nat.mul_assoc 5] at this
    unfold lead at this
    omega
  exact on_wire old new sender (h.backward fin receiving span) fin last
    (Nat.le_trans early (Nat.le_add_right ..)) cost live

theorem anchor (receiving : Anchor F u₀ w₀ u₂ j a₀)
    (early : S₁.first≤headAt u₂) (after : headAt u₂+(j-a₀)≤r+s.δ)
    (named : msg.applies (F.line (erase (S₁.script t))) s.δ r q') :
    ∃ x, Landed F v q S₁ t v₀ w₀ x (i'+k) (headAt u₂+(j+k-a₀)) := by
  obtain ⟨sender,live,cost⟩ := send h fin old prior ready open₀ long
  have within : WellFormed L (erase (S₁.script t)) := by rw [new];exact receiving.origin.segment.1
  have charge := (due_minimum named (F.measured _ within)).2
  have span : (F.line (openedTape u₂ w₀)).clock s.δ (headAt u₂+(j-a₀))+449*s.δ≤
      (F.line (openedTape u₂ w₀)).clock s.δ q' := by
    rw [←new]
    have := (F.line (erase (S₁.script t))).ordered s.δ after
    have := (F.line (erase (S₁.script t))).at_most s.δ (Nat.le_add_right r s.δ)
    have := Nat.mul_le_mul_right s.δ long
    rw [wireLead_eq,Nat.mul_assoc 5] at this
    unfold lead at this
    omega
  rw [show headAt u₂+(j+k-a₀)=headAt u₂+(j-a₀)+(j+k-max j a₀) by omega]
  exact on_wire old new sender (h.anchored fin receiving span) fin last
    (by omega) cost live

end Landed
end Dossier
end
end GSH.Mixed.Cold

