module

public import GSH.PortCall.Observer

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


def Departure (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d) (m₀ : Mandate p M V)
    (r q : Nat) :=
  (Attend (F.changed w) r ∧ m₀.aim.Moves (F.line (erase w)) s.δ r q) ∨
  (q=headAt w ∧ Through t ∧ m₀.aim.Closes (F.line (erase w)) r)

namespace PortIssue
variable (e : PortIssue J E S t a c i)
include e

theorem enact (suitable : o.plan.valid)
    (stage : a.output≤r) (early : r≤headAt (S.script t))
    (go : Departure F (S.script t) t o.plan r q) :
    ∃ j k, S.position t j=q ∧ S.position t k=r ∧ F.Travel S.past t k j o := by
  have past := Nat.le_trans e.ordered stage
  obtain ⟨gap,stamp⟩ := receives (w:=S.past) (t:=t) past early
  have h : headAt S.past≤r := past
  rcases go with ⟨on,mv⟩ | ⟨endAt,through,term⟩
  · have after : S.first≤q := Nat.le_trans past (Nat.le_of_lt mv.1)
    have last : q≤headAt (S.script t) := by
      rw [←erase_head]
      exact F.inside e.valid mv.site.1
    obtain ⟨x,y⟩ := receives (w:=S.past) (t:=t) after last
    refine ⟨_,_,y,stamp,e.valid,suitable,gap,.inl ⟨x,?_,?_⟩⟩
    · rwa [stamp]
    rw [stamp,y]
    exact (current_moves h).mpr mv
  refine ⟨t.length,_,?_,stamp,e.valid,suitable,gap,.inr ⟨rfl,through,?_⟩⟩
  · rw [position,stop,endAt,script,length_at]
  rw [stamp]
  exact (current_close h).mpr term
end PortIssue


end Dossier
end
end GSH.Mixed.Cold

