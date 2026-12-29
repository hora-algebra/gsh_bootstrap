module

public import GSH.Mixed.Composition

@[expose] public section

/-!
The first position inspected by a general rewrite is after the
checkpoint when the successful grant is fresh in the resumed episode.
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


theorem Granted.reserve_fresh (k : Reserves J)
    (d : S.Granted J E t (i+1) j d₀) : safeGeneral p.L.k d₀.plan.aim.target := by
  obtain ⟨_,_,a,_,rfl⟩ := d.applied
  exact fresh_turn k (Dispatching.ordered_slot.mp a).2.2.2.2

theorem Granted.busy_after (d : S.Granted J E t i j d₀)
    (enough : safeGeneral p.hist d₀.plan.aim.target) (gen : d₀.plan.aim.general) :
    (F.line (erase S.past++t)).chart.step S.first p.hist < S.position t j := by
  let P := F.changed (S.script t)
  obtain ⟨k,n,r,_,_,_,_,eq,b⟩ := d.reference gen
  have u : P.chart.step S.first p.hist < S.position t j :=
    Nat.lt_of_le_of_lt
      (Nat.le_trans (P.chart.order_time (enough _ _ eq) _)
        (P.chart.order_start (bounds S.past t k).1 _)) b.before
  have a : P.chart.step S.first p.hist=
      (F.line (erase (S.script t))).chart.step S.first p.hist := by
    exact Journal.continue_on _ S.past t (Nat.le_refl _) _
  rw [a,script,attach,erase_add,returns] at u
  exact u


namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem room (d : S₁.Granted J E t i j d₀) (enough : safeGeneral p.hist d₀.plan.aim.target)
    (gen : d₀.plan.aim.general) : F.scope p.hist S.past x (t.take j) (t.drop j) := by
  have a : S₁.first=headAt S.past+headAt x := h.base
  rw [Almanac.scope]
  right
  have t₁ : erase S.past++x++t.take j++t.drop j=erase S₁.past++t := by
    rw [h.text,List.append_assoc,List.take_append_drop]
  rw [t₁,head_advance,←Nat.add_assoc,←a]
  exact d.busy_after enough gen

end Passage


namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem fresh_success (k : Reserves J) (age : p.hist≤p.L.k)
    (d : S₁.Granted J E t (i+1) j d₀) (ord : d₀.plan.mode≠Pay.Mode.terminalV) :
    Equivalent E (S.advance F (x++t) (x.length+j) d₀.plan)
      (S₁.advance F t j d₀.plan) (t.drop j) :=
  h.resumed h.typed h.pilot h.warm (.refl _) (h.funded d)
    (h.room d fun _ _ u => Nat.le_trans age (d.reserve_fresh k _ _ u)) d ord

end Outlook

end Dossier
end
end GSH.Mixed.Cold

