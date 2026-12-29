module

public import GSH.Mixed.SuffixRows

@[expose] public section

/-!
A warm transfer reproduces all notices and their visit clocks,
up to the constant offset at the new origin. The nature of
the transfer (free or held) is immaterial for this comparison.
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


namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem time (J : Dispatching F) (E : Ledger F) (j : Nat) :
    (S.sample J E (x++t)).clock (x.length+(j+1))+(S₁.sample J E t).clock 1=
      (S₁.sample J E t).clock (j+1)+(S.sample J E (x++t)).clock (x.length+1) := by
  rw [←Nat.add_assoc,Archive.time h.ok,Archive.time h.valid _ _ 0,
    Archive.time h.valid,Archive.time h.ok,h.pos,h.atCut]
  have zero : S₁.position t 0=S₁.first := Journal.start ..
  rw [zero]
  exact h.pair.count (bounds S₁.past t j).1

theorem home (E : Ledger F) (i : Nat) :
    E.untilAt S.past (x++t) (x.length+i)=x.length+E.untilAt S₁.past t i := by
  by_cases good : FirstGap t i
  · have a := (h.canonical i).mpr good
    obtain ⟨b,e⟩ := E.settles (w:=S₁.past) good
    have c := (h.canonical _).mpr b
    have same : E.closeAt (S.script (x++t)) (S.position (x++t) (x.length+i))=
        S.position (x++t) (x.length+E.untilAt S₁.past t i) := by
      rw [h.pos,h.pos]
      have b : S₁.position t _=E.closeAt (S₁.script t) (S₁.position t i) := e

      rw [b,Ledger.closeAt,Ledger.closeAt,h.pair.text,h.pair.valid]
    rw [Ledger.untilAt,ite_eq_left a]
    change localAt S.past (x++t)
      (E.closeAt (S.script (x++t)) (S.position (x++t) (x.length+i)))=_
    rw [same]
    exact local_point _ c
  rw [Ledger.untilAt,ite_eq_right (mt (h.canonical i).mp good),Ledger.untilAt,ite_eq_right good]

theorem messages (warm : Warm E S₁.first (S.script (x++t)) (S₁.script t))
    (pilot : Calibrated E) (i : Nat) :
    E.announce (S.script (x++t)) (S.position (x++t) (x.length+i))=
      E.announce (S₁.script t) (S₁.position t i) := by
  rw [h.pos]
  exact warm.announce pilot h.ok (h.pair.start.imp id And.left)
    (bounds S₁.past t i).1

theorem records (warm : Warm E S₁.first (S.script (x++t)) (S₁.script t))
    (pilot : Calibrated E) (J : Dispatching F) :
    (S.sample J E (x++t)).Match (S₁.sample J E t) x.length := by
  refine ⟨List.length_append,?_,?_⟩
  · rintro (_|i) lo
    · omega
    have e : E.signal S.past (x++t) (x.length+i)=E.signal S₁.past t i := by
      rw [Ledger.signal,Ledger.signal,h.canonical,show E.announce (attach S.past (x++t))
        (point S.past (x++t) (x.length+i))=E.announce (attach S₁.past t) (point S₁.past t i)
        from h.messages warm pilot i]

    rw [←Nat.add_assoc]
    change (E.signal S.past (x++t) _).notice (E.untilAt S.past (x++t) _+1)=_
    rw [e,h.home E i,Nat.add_assoc]
    rfl
  rintro (_|i) b
  · omega
  exact h.time _ _ i

end Passage

end Dossier
end
end GSH.Mixed.Cold

