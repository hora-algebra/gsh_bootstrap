module

public import GSH.Mixed.Cap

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

variable {o : Ticket p M V}



def duration (p : Param) := 30*p.L.H+1401

theorem Granted.duration (h : S.Granted J E t i j d₀)
    (a : d₀.plan.mode≠Pay.Mode.terminalV) :
    E.beat S.past t j < E.beat S.past t (i-1)+Dossier.duration p := by
  obtain ⟨k,o,v,y,rfl⟩ := h.applied
  have m := y.ord a
  have low := drawn_early y.1 v
  have high := normal_cap (E:=E) (Applied_packed v) y.1 m.2.1 m.2.2
  unfold Dossier.duration
  omega

theorem Phase.duration (a : Phase J E v S w t) (h : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    block (F.changed v) (S.position t j) ≤
      block (F.changed v) (S.position t (i-1))+Dossier.duration p := by
  have late := h.1.duration o
  have l : i-1<j := by
    have := h.1.present
    have := h.1.positive
    omega
  have pos := a.actual_visit h o
  have old := a.aligned (h.2.down l) (i:=S.position t (i-1))
    (Nat.le_add_right _ _) (Nat.le_refl _)
    (Nat.lt_of_le_of_lt (point_order _ _ (Nat.le_of_lt l)) pos.1)

  have span := a.span_count h o
  have earn : block (F.changed v) S.first≤block (F.changed v) (S.position t j) :=
    (F.changed v).label_mono (Nat.le_of_lt (h.1.ordinary o).2.1)
  have earn' : block (F.changed (S.script t)) S.first≤block (F.changed (S.script t)) (S.position t j) :=
    Line.label_mono _ (Nat.le_add_right _ _)
  rw [beat_read E h.1.valid,beat_read E h.1.valid] at late
  unfold elapsed at span
  split at span <;> omega


end Dossier
end
end GSH.Mixed.Cold

