module

public import GSH.Mixed.Phases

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



theorem elapsed_clock {P : Line} (live : i<P.bound) (r : Nat) :
    elapsed P r i=P.arrival (P.pick 0) i-block P r := by
  unfold elapsed
  split
  · next k =>
    obtain ⟨_,_,e⟩ := k
    rw [P.ordinary_arrival live e,Nat.add_zero];rfl
  next k =>
    have c : i<P.chart.step (P.pick 0) (P.earlier (P.pick 0) i) :=
      Nat.lt_of_le_of_ne (P.earlier_def _ _) (fun e => k ⟨live,_,e.symm⟩)
    rw [P.shortened_arrival live c];rfl

namespace Dossier

namespace Phase
variable (h : Phase J E v S w t)
include h

theorem start_block :
    block (F.changed (attach w t)) S.first=block (F.changed v) S.first := by
  rcases h.previous.endClass with ⟨zero,rfl,_⟩|⟨_,a,_⟩
  · by_cases k : S.first<(F.changed (S.script t)).bound
    · have e := h.later.uncovered h.held Quiet.initial (Nat.le_add_right _ _) k
      exact e.label (e.pick 0) (Nat.le_refl _)
    unfold block
    have r : (F.changed v).bound=(F.changed (attach [] t)).bound :=
      h.route.trans h.held.link.stop

    apply Nat.le_antisymm
    · apply (Line.label_le _).mpr
      have z := h.held.link.stop
      omega
    apply (Line.label_le _).mpr
    rw [h.route]
    omega
  have e := h.later.uncovered h.held Quiet.initial (Nat.le_add_right _ _) a.1
  exact e.label (e.pick 0) (Nat.le_refl _)

theorem actual_visit (g : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) : Attend (F.changed v) (S.position t j) := by
  have nxt := h.next g o
  have a := (nxt.present Quiet.initial (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [advance_first] at a
  exact a.mp (g.1.applies_hit o)

theorem actual_amount (g : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    block (F.changed v) (S.position t j)=(F.changed (attach w t)).arrival
      ((F.changed (attach w t)).pick 0) (S.position t j) := by
  have nxt := h.next g o
  have e := nxt.start_block
  rw [advance_first] at e
  rw [←e]
  have l := (g.1.ordinary o).2.2
  have r := h.held.raw l

  cases gen : d₀.plan.aim.general with
  | false =>
    rw [actual_restore gen]
    obtain ⟨k,_,_,_,b,m⟩ := g.1.motion o
    obtain ⟨_,_,u⟩ := (h.held.attend (Nat.le_add_right _ _)).mp (m.ordinary b gen)
    exact (Line.ordinary_arrival _ r.1 u).symm
  | true =>
    have ext := g.1.extended o h.held gen
    rw [Almanac.changed,←ext.same]
    exact ext.elapsed (P:=F.line (erase _)) r

theorem span_count (g : S.Due J E t i j d₀)
    (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    elapsed (F.changed (S.script t)) S.first (S.position t j)=
      block (F.changed v) (S.position t j)-block (F.changed v) S.first := by
  have le := Nat.le_of_lt (g.1.ordinary o).2.1
  rw [h.actual_amount g o,←h.start_block,
    ←elapsed_clock (h.held.raw (g.1.ordinary o).2.2).1]
  have n := h.held.count le
  unfold elapsed
  rw [h.held.attend le]
  omega

end Phase

end Dossier
end
end GSH.Mixed.Cold

