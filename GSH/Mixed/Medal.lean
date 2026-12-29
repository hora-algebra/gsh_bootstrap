module

public import GSH.Mixed.ClaimedPost
public import GSH.Mixed.Core.Selection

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}



structure Crossing (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (i j : Nat) (d : Bid p M V) : Prop where
  phase : Phase J E v S w t
  due : S.Due J E t i j d
  ordinary : d.plan.mode≠Pay.Mode.terminalV

def medal (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (i j : Nat) (d : Bid p M V) : Award where
  born := 2*(block (F.changed v) (S.position t (i-1))-1)
  hit := block (F.changed v) (S.position t j)-1
  kind := if low d.plan then .low else .high
  installed := decide (i=0)

def Won (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (a : Award) :=
  ∃ S w t i j d, Crossing J E v S w t i j d ∧ medal F v S t i j d=a

theorem strict_block {P : Line} (u : Attend P j) (b : i<j) :
    block P i<block P j := by
  obtain ⟨l,k,e⟩ := u
  have d : block P j=k+1 := P.visit e l
  have n : block P i≤k := Nat.le_of_not_gt (fun h =>
    Nat.not_le_of_gt b (e ▸ (P.lt_label.mp h).1))
  omega

namespace Crossing
variable (h : Crossing J E v S w t i j d₀)
include h

theorem granted : S.Granted J E t i j d₀ := h.due.1
theorem quiet : S.Quiet J E t j := h.due.2
theorem visit : Attend (F.changed v) (S.position t j) :=
  h.phase.actual_visit h.due h.ordinary
theorem tick : i-1<j := by
  have := h.granted.present
  have := h.granted.positive
  omega
theorem before : S.position t (i-1)<S.position t j :=
  point_strict _ (h.granted.ordinary h.ordinary).1 h.tick
theorem positive : block (F.changed v) (S.position t (i-1))<
    block (F.changed v) (S.position t j) := strict_block h.visit h.before

theorem latency :
    block (F.changed v) (S.position t j)+E.beat S.past t (i-1)=
      block (F.changed v) (S.position t (i-1))+E.beat S.past t j+
        (if Attend (F.changed (S.script t)) (S.position t j) then 0 else 1) := by
  have old := h.phase.aligned (h.quiet.down h.tick) (i:=S.position t (i-1))
    (Nat.le_add_right _ _) (Nat.le_refl _) (Nat.lt_trans h.before h.visit.1)

  have span := h.phase.span_count h.due h.ordinary
  have y := (h.granted.ordinary h.ordinary).2.1
  have earn : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    Line.label_mono _ (Nat.le_of_lt y)
  have earn' : block (F.changed (S.script t)) S.first≤block (F.changed (S.script t)) (S.position t j) :=
    Line.label_mono _ (Nat.le_of_lt y)
  rw [beat_read E h.granted.valid,beat_read E h.granted.valid]
  unfold elapsed at span
  omega

theorem mature (k : i≠0) :
    block (F.changed v) (S.position t (i-1)) + (E.times.near+E.times.delay)≤
      block (F.changed v) (S.position t j) := by
  have l := h.latency
  rw [beat_read E h.granted.valid,beat_read E h.granted.valid] at l
  have order : block (F.changed (S.script t)) (S.position t (i-1))+
      (E.times.near+E.times.delay)≤block (F.changed (S.script t)) (S.position t j) :=
    (h.granted.waited.resolve_left h.ordinary).resolve_left k
  omega

end Crossing

end Dossier
end
end GSH.Mixed.Cold

