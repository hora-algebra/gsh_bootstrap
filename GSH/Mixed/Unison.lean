module

public import GSH.Mixed.PastAt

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

structure Unison (E : Ledger F) (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  actual : Choir E (S.script t) (S₁.script t) S.first S₁.first
  same : S.start=S₁.start

namespace Unison
variable (h : Unison E S S₁ t)
include h

theorem signal (i : Nat) :
    SignalAt U ((S₁.first:Int)-S.first)
      (E.signal S.past t i) (E.signal S₁.past t i) := by
  by_cases b : FirstGap t i
  · rw [Ledger.signal,Ledger.signal,ite_eq_left b,ite_eq_left b]
    exact h.actual.voice (gap t i)
  rw [Ledger.signal,Ledger.signal,ite_eq_right b,ite_eq_right b]
  exact SignalAt.silent ..

theorem last (i : Nat) :
    E.untilAt S.past t i=E.untilAt S₁.past t i := by
  by_cases b : FirstGap t i
  · rw [Ledger.untilAt,Ledger.untilAt,ite_eq_left b,ite_eq_left b,localAt,localAt]
    have z : E.closeAt (attach S.past t) (point S.past t i)+headAt S₁.past=
        E.closeAt (attach S₁.past t) (point S₁.past t i)+headAt S.past :=
      h.actual.last (gap t i)
    congr 1
    omega
  rw [Ledger.untilAt,Ledger.untilAt,ite_eq_right b,ite_eq_right b]

theorem beat (i : Nat) :
    E.beat S.past t i+E.beat S₁.past t 0=E.beat S₁.past t i+E.beat S.past t 0 := by
  rw [beat_read E h.actual.valid,beat_read E h.actual.valid,
    beat_read E h.actual.other,beat_read E h.actual.other]
  simp only [position,point,show gap t 0=0 from rfl,Nat.add_zero]
  exact h.actual.offset (gap t i)

theorem zero :
    DisclosureAt U ((S₁.first:Int)-S.first)
      (Message.old (S.start.held S.first)) (Message.old (S₁.start.held S₁.first)) := by
  rw [h.same]
  exact DisclosureAt.initial ..

theorem sign (J : Dispatching F)
    (a : ((S.sample J E t).notice i).present)
    (b : ((S.sample J E t).notice (j+1)).present) :
    (S.sample J E t).sign U i (j+1) ↔ (S₁.sample J E t).sign U i (j+1) := by
  cases i with
  | zero => exact same_signed (h.zero.row a) ((h.signal j).column b)
  | succ i => exact same_signed ((h.signal i).row a) ((h.signal j).column b)

end Unison

end Dossier
end
end GSH.Mixed.Cold

