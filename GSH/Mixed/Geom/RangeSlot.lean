module

public import GSH.Mixed.Geom.RangeBand
public import GSH.Mixed.CleanVisit
public import GSH.Mixed.ClaimedPost
public import GSH.Mixed.OfferedSeat

@[expose] public section

/-! A checkpoint for the small low alternative. No
recipient history participates in choosing this checkpoint. -/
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


variable {a z h t₀ i' j' y₀ : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {l right : Incidence.Program α M V D₀ b Aux g.d}
    {d₁ : Bid p M V} {fin : F.Final} {hv : Listed V}


def vCap (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v : Journal α M (Record D₀ M V b Aux) g.d) (a : Nat) :=
  (F.line (erase v)).chart.step a p.L.d

def vGap (E : Ledger F) :=
  p.L.R+100000+E.times.near+E.pilot.lag+p.L.k

def vWindow (E : Ledger F) := 2*stride E.times.near+vGap E+1

def Matured (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (m : Nat) :=
  ∀ ⦃i j d⦄, S.Due J E t i j d → i≤m →
    E.beat S.past t (i-1)+vGap E<E.beat S.past t m

structure VSlot (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) (a : Nat) : Prop extends Located J E v q S w x where
  visit : Attend (F.changed v) q
  limit : q≤vCap F v a
  charge : (F.line (erase v)).clock s.δ a+p.L.d*s.δ≤(F.line (erase v)).clock s.δ q
  recent : p.hist<block (F.changed v) q
  clear : Clear E S (x++rest v q) (E.beat S.past (x++rest v q) x.length)
  due : ∀ ⦃i j d⦄, S.Due J E (x++rest v q) i j d → i≤x.length →
    (vCap F v a<S.position (x++rest v q) j ∨ d.plan.mode=Pay.Mode.terminalV) ∧
    ((x=[] ∧ i=0) ∨
      (E.beat S.past (x++rest v q) (i-1)+vGap E<E.beat S.past (x++rest v q) x.length ∧
       (F.line (erase v)).clock s.δ q+(100*(p.L.k+1)+3000)*s.δ<
         (F.line (erase v)).clock s.δ (vCap F v a)))

namespace VSlot
variable (h₀ : VSlot J E v q S w x a)
include h₀

theorem range (text : erase v=l++t) (base : a=headAt l+Tape.prospect s k t) :
    VRange F l t k q := by
  have valid : WellFormed L (erase v) := by
    rw [h₀.phase.text]
    exact h₀.phase.reached.segment.1
  have live : q<F.stop (erase v) := h₀.live
  have site : (F.line (erase v)).site q := h₀.visit.alive.2
  have near := h₀.limit
  have far := h₀.charge
  unfold vCap at near
  rw [text] at valid live site near far
  rw [base] at near far
  exact ⟨valid,live,site,near,far⟩

theorem from_boundary (text : erase v=l++t) (base : headAt l≤a) :
    (F.line (l++t)).clock s.δ (headAt l)+p.L.d*s.δ≤(F.line (l++t)).clock s.δ q := by
  rw [←text]
  exact Nat.le_trans (Nat.add_le_add_right ((F.line _).ordered s.δ base) _) h₀.charge

end VSlot

end Dossier
end
end GSH.Mixed.Cold
