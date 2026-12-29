module

public import GSH.Mixed.VGiveV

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

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

namespace VCross
variable (port : VCross J E v l right t₀ k q (via name row f) S₂ y)
include port

theorem acted :
    Arrived J E (S₂.advance F (y++rest v q) y.length (relay name row f)) (rest v q) :=
  port.recv

theorem position_at :
    q+headAt right=(S₂.advance F (y++rest v q) y.length (relay name row f)).first+headAt l := by
  rw [advance_first,Dossier.position,Journal.cut];exact port.position

theorem reach :
    Attend (F.changed ((S₂.advance F (y++rest v q) y.length (relay name row f)).script (rest v q)))
      (S₂.advance F (y++rest v q) y.length (relay name row f)).first := by
  obtain ⟨w,ord⟩ := port.acted.enrolled
  exact (ord.endClass.resolve_left (by
    intro f₀
    have := f₀.1
    have := port.position_at
    have := port.behind
    omega)).2.1

theorem readout :
    erase ((S₂.advance F (y++rest v q) y.length (relay name row f)).script (rest v q))=
    erase (S₂.script (y++rest v q)) := by
  rw [port.receipt]
  simpa only [List.drop_left,port.receipt] using advance_full (S:=S₂) (t:=y++rest v q) (j:=y.length)
    (F:=F) (z₀:=relay name row f)

theorem flow
    (loc : Located J E v q S w x)
    (visit : Attend (F.changed (S.script (x++rest v q))) q)
    (far : (F.line (erase v)).clock s.δ (headAt l)+1002*s.δ≤(F.line (erase v)).clock s.δ q) :
    VFlow F S x (S₂.advance F (y++rest v q) y.length (relay name row f)) (rest v q)
      (headAt l) (headAt right) := by
  have pos : S.first+headAt x=q := by simpa only [Dossier.position,Journal.cut,first] using loc.stamp
  have lat := port.late
  rw [←port.readout] at lat
  have big := lat.discrepancy port.position_at (Nat.le_of_lt port.behind)
  refine ⟨loc.canonical,?_,?_,?_,?_,?_,port.reach,?_⟩
  · rw [←loc.phase.word];exact lat
  · rw [pos]; exact port.position_at
  · rw [←loc.phase.word,pos];omega
  · omega
  · rw [pos];exact visit
  intro z more
  refine iff_of_false ?_ ((Cold.Pending.clear _ _) _ (Nat.lt_add_of_pos_right more))
  exact (Cold.Pending.clear _ _) _ (by unfold first;omega)

end VCross

end Dossier
end
end GSH.Mixed.Cold

