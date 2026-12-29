module

public import GSH.Mixed.Geom.ArriveLate
public import GSH.Mixed.Geom.ArriveCharge
public import GSH.Joining.Early

@[expose] public section

/-! Landing geometry of a high receipt in a successor segment.
The receiver may have an unrelated history or several symbols
at one projected coordinate. -/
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


def leadCost (p : Param) := 1104+100*p.hist+100*p.L.d

theorem leadCost_eq (p : Param) (δ : Nat) :
    leadCost p*δ=102*δ+lead p δ := by
  unfold leadCost lead
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 100,Nat.mul_assoc 100]
  omega

namespace Arriving

theorem of_recipient
    (ready : Recipient F (erase v) l q ahead post slack)
    (open₀ : (F.line (erase v)).pick (gate s ahead l)<F.stop (erase v))
    (long : leadCost p≤5*((p.L.H+1)/2))
    (meet : Joining.Meet F (erase v) (erase (S₁.script t)) l l')
    (shared : Boundary.Suffix F (erase v) (erase (S₁.script t)) l l')
    (past : S₁.first≤l') :
    ∃ j k, Arriving F v q S₁ t j (l+k) (l'+k) := by
  obtain ⟨live,cost⟩ := ready.charge shared.ha open₀
  have bound := Nat.mul_le_mul_right s.δ long
  rw [leadCost_eq,Nat.mul_assoc 5] at bound
  exact of_meet meet shared.shield.stop past (by omega) live.1

variable {W : Control R} {w₀ w₁ : Word α} {b₀ b₁ : Nat}
    {data₀ data₁ : Run α → Prior → Record D₀ M V b Aux}

theorem of_physical
    (ready : Recipient F (erase v) (W.coord w₀ b₀) q ahead post slack)
    (open₀ : (F.line (erase v)).pick (gate s ahead (W.coord w₀ b₀))<F.stop (erase v))
    (long : leadCost p≤5*((p.L.H+1)/2))
    (same : TwinSuffix T W w₀ w₁ b₀ b₁ data₀ data₁ (erase v) (erase (S₁.script t)))
    (fin : F.Final) (last : Boundary.AtLast F)
    (small : L≤80*g.base)
    (left : Segment L (erase v)) (right : Segment L (erase (S₁.script t)))
    (past : S₁.first≤W.coord w₁ b₁) :
    ∃ j k, Arriving F v q S₁ t j (W.coord w₀ b₀+k) (W.coord w₁ b₁+k) := by
  have live : W.coord w₀ b₀≤F.stop (erase v) := by
    have aux : IsFirst (F.line (erase v)).site (F.stop (erase v)) (gate s ahead (W.coord w₀ b₀))
        ((F.line (erase v)).pick (gate s ahead (W.coord w₀ b₀))) := search _ _ _
    have := aux.lower
    unfold gate GSH.Sites.front at *
    omega
  have shared := Boundary.from_twin last fin left.1 right.1 small live same
  have common := Joining.early (F:=F) same left.1 right.1
  have meet := common.revise fin last small (Joining.Revises.single left _)
    (Joining.Revises.single right _)
  exact of_recipient ready open₀ long meet shared past

end Arriving
end Dossier
end
end GSH.Mixed.Cold

