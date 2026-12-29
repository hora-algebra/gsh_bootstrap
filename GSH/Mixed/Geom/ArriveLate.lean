module

public import GSH.Mixed.Arriving
public import GSH.Mixed.Geom.MeetLate

@[expose] public section

/-! A late reference at a physical seam has one canonical receiver
gap, even when several syntax symbols have the same letter index. -/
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



namespace Arriving

theorem of_late (later : Late F (erase v) (erase (S₁.script t)) l l')
    (past : S₁.first≤l')
    (far : (F.line (erase v)).clock s.δ l+lead p s.δ≤(F.line (erase v)).clock s.δ q)
    (live : q<F.stop (erase v)) :
    ∃ j, Arriving F v q S₁ t j l l' := by
  have pos := (F.measured _ later.old).pos
  have lt : l<q := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F.line (erase v)).ordered s.δ no
    unfold lead at far
    omega
  let q' := q+l'-l
  have eq : q+l'=q'+l := by unfold q';omega
  have new := (later.live eq).mp live
  have fit := F.within _ later.new
  rw [erase_head] at fit
  have lo : headAt S₁.past≤q' := by change S₁.first≤_;omega
  have hi : q'≤headAt (S₁.script t) := by omega
  obtain ⟨cut,e⟩ := Journal.receives (w:=S₁.past) (t:=t) lo hi
  exact ⟨_,cut,later,past,by rw [position,e,eq],far⟩

theorem of_meet
    (meet : Joining.Meet F (erase v) (erase (S₁.script t)) l l')
    (eq : F.stop (erase v)+l'=F.stop (erase (S₁.script t))+l)
    (past : S₁.first≤l')
    (far : (F.line (erase v)).clock s.δ l+102*s.δ+lead p s.δ≤(F.line (erase v)).clock s.δ q)
    (live : q<F.stop (erase v)) :
    ∃ j k, Arriving F v q S₁ t j (l+k) (l'+k) := by
  have p₀ : (F.line (erase v)).clock s.δ l+104*s.δ≤(F.line (erase v)).clock s.δ q := by
    unfold lead at far
    omega
  obtain ⟨k,⟨left,_⟩,late⟩ := meet.late p₀ eq
  obtain ⟨j,cert⟩ := of_late late (Nat.le_trans past (Nat.le_add_right ..))
    (by unfold Joining.Short at left;omega) live
  exact ⟨j,k,cert⟩

theorem offset (h : Arriving F v q S₁ t j (l+k) (l'+k))
    (pay : q+l'=q'+l) :
    S₁.position t j=q' := by have := h.eq;omega

theorem raw (h : Arriving F v q S₁ t j l l') (q₀ : q+l'=q'+l) :
    S₁.position t j=q' := by have := h.eq;omega

end Arriving
end Dossier
end
end GSH.Mixed.Cold

