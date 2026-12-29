module

public import GSH.Mixed.Eligible

@[expose] public section

/-!
Fresh successful proposals before testing the accessible aperture.
These tests on the episode are reproduced exactly, even for a
general proposal whose payment is off the ordinary itinerary.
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


structure Prospective (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F)
    (E : Ledger F) (t : Incidence.Program α M V D₀ b Aux g.d)
    (i j : Nat) (b : Bid p M V) : Prop where
  applied : J.applyFor E S.past S.start t i j b
  signal : ((S.sample J E t).notice i).present
  checks : (S.poll J E t).Wins i
  waited : Shots.ready F S.past (E.times.near+E.times.delay) t i j b

theorem prospect :
    S.Granted J E t i j d₀ ↔ S.Prospective J E t i j d₀ ∧ S.admitted F t j d₀.plan :=
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b,c,d⟩,e⟩,fun ⟨⟨a,b,c,d⟩,e⟩ => ⟨a,b,c,d,e⟩⟩

theorem fresh :
    S.Prospective J E t (i+1) j d₀ ↔ S.Eligible J E t i j d₀ ∧
      ((S.sample J E t).notice (i+1)).present ∧
      (S.sample J E t).Rest E.times U (i+1) ∧
      Shots.ready F S.past (E.times.near+E.times.delay) t (i+1) j d₀ := by

  constructor
  · rintro ⟨a,b,c,d⟩
    obtain ⟨earlier,rest⟩ := (Booklet.separate b).mp c
    exact ⟨⟨a,earlier⟩,b,rest,d⟩
  rintro ⟨⟨a,earlier⟩,b,c,d⟩
  exact ⟨a,b,(Booklet.separate b).mpr ⟨earlier,c⟩,d⟩


namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem ready :
    Shots.ready F S.past m (x++t) (x.length+i+1) (x.length+j) d₀ ↔
    Shots.ready F S₁.past m t (i+1) j d₀ := by
  have e := h.pair.offset (bounds S₁.past t i).1 (bounds S₁.past t j).1
  simp only [Shots.ready,Nat.add_sub_cancel,h.same]
  simp only [script] at e
  apply or_congr Iff.rfl
  omega

theorem prospective :
    S.Prospective J E (x++t) (x.length+i+1) (x.length+j) d₀ ↔
      S₁.Prospective J E t (i+1) j d₀ := by
  rw [fresh,fresh,h.transfers,h.ready,Nat.add_assoc]
  apply and_congr_right
  intro a
  rw [(h.board J).visible (Nat.succ_pos _),h.checks a]

end Outlook

end Dossier
end
end GSH.Mixed.Cold

