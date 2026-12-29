module

public import GSH.Mixed.Together

@[expose] public section

/-!
Continuation after a common issue. Rewriting both ordinary histories
at the same places preserves the earlier passage. In particular we
do not need a separate assumption on warmth of the successor.
-/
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


variable {z₁ : Mandate p M V}

structure Equivalent (E : Ledger F)
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop extends Outlook E S [] S₁ t where
  start_eq : S.start=S₁.start
  cache_eq : S.cache=S₁.cache


namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem entered_warm (warm : Warm E S₁.first (S.script (x++t)) (S₁.script t))
    (plan : Together z₀ d₁.plan)
    (far : d₁.plan.aim.general → F.scope p.hist S.past x (t.take j) (t.drop j))
    (pay : S₁.Granted J E t i j d₁)
    (ord : d₁.plan.mode≠Pay.Mode.terminalV) :
    Warm E (S₁.position t j)
      ((S.advance F (x++t) (x.length+j) z₀).script (t.drop j))
      ((S₁.advance F t j d₁.plan).script (t.drop j)) := by
  obtain ⟨u,k,l,z⟩ := h.entered plan (pay.grows ord) far
  have len : headAt S₁.past=headAt (attach S.past x) := by rw [length_at];exact h.base
  have prev : attach (attach S.past x) t=S.script (x++t) := by simp [attach,script]
  have w₀ : Warm E (headAt (attach S.past x)) (attach (attach S.past x) t)
      (attach S₁.past t) := by rw [←len,prev];exact warm
  have live : headAt (attach S.past x)<(F.changed (attach (attach S.past x) t)).bound := by
    rw [←len,prev,h.pair.common.stop]
    exact Nat.lt_trans (pay.ordinary ord).2.1 (pay.ordinary ord).2.2.1
  have plain₀ : erase (u++Journal.plain (t.drop j))=t := by
    rw [erase_add,z,returns,List.take_append_drop]
  simp only [script,k,l,attach,List.append_assoc]
  have h₁ := (w₀.patch len live plain₀).shift (by rw [←len];exact (bounds S₁.past t j).1)
  simpa only [position,attach,List.append_assoc] using h₁

theorem resumed (typed : Archive.Typed E) (pilot : Calibrated E)
    (warm : Warm E S₁.first (S.script (x++t)) (S₁.script t))
    (plan : Together z₀ d₁.plan)
    (cash : S.aperture F (x++t) (x.length+j) z₀=S₁.aperture F t j d₁.plan)
    (far : d₁.plan.aim.general → F.scope p.hist S.past x (t.take j) (t.drop j))
    (pay : S₁.Granted J E t i j d₁)
    (ord : d₁.plan.mode≠Pay.Mode.terminalV) :
    Equivalent E (S.advance F (x++t) (x.length+j) z₀)
      (S₁.advance F t j d₁.plan) (t.drop j) := by
  obtain ⟨a,b⟩ := h.compatible plan cash
  have w₀ := h.entered_warm warm plan far pay ord
  refine ⟨Passage.direct ?_ typed pilot ?_ (by rw [a]),a,b⟩
  · have ok : Almanac.permitted L ((S₁.advance F t j d₁.plan).script (t.drop j)) := by
      rw [Almanac.permitted,advance_full];exact h.valid
    have c := (w₀.symm.coupled (pay.applies_hit ord)).symm
    refine ⟨c.valid.mpr ok,rfl,?_,?_⟩
    · exact .inl rfl
    rw [advance_first]
    exact c
  · rw [advance_first];exact w₀

end Passage

end Dossier
end
end GSH.Mixed.Cold

