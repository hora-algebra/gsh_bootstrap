module

public import GSH.Mixed.HHHigh
public import GSH.Mixed.Geom.HorizonSignal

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem owner (own : a.Own c L (erase w)) (after : q≤a.output) :
    ∃ a' c' : PortRef α M V D₀ b Aux g.d, a'.Own c' L (erase v) ∧ PairAt q q' j j' a.output a'.output ∧
      PairAt q q' j j' c.output c'.output ∧
      SignalAt U ((j':Int)-j) (E.announce w a.output) (E.announce v a'.output) ∧
      (E.pilot.Qualified E.radius w a.output ↔ E.pilot.Qualified E.radius v a'.output) := by
  have lt := h.horizon.strict own.start.1 after
  obtain ⟨a',c',new,pos,e,f,yes⟩ := h.horizon.slot own lt
  have := own.order
  have := new.order
  refine ⟨a',c',new,.inr ⟨lt,pos,e.output⟩,.inr ⟨by omega,by omega,f.output⟩,yes,?_⟩
  rw [(E.low_at h.horizon.old.ok own).1,(E.low_at h.horizon.new.ok new).1] at yes
  exact yes.weak

theorem active (ok : Equipped J E) (after : q≤i) (yes : (E.announce w i).present) :
    ∃ i', PairAt q q' j j' i i' ∧ PairAt q q' j j' (E.closeAt w i) (E.closeAt v i') ∧
      SignalAt U ((j':Int)-j) (E.announce w i) (E.announce v i') := by
  by_cases slot : (E.announce w i).isSlot
  · obtain ⟨a,c,own,rfl,_⟩ := PortRef.Owned.spots (E.owns slot).2
    obtain ⟨a',c',new,e,f,d,_⟩ := h.owner own after
    refine ⟨a'.output,e,?_,d⟩
    rwa [(E.low_at h.horizon.old.ok own).2,(E.low_at h.horizon.new.ok new).2]
  have att := ((E.visit slot).mp yes).2
  obtain ⟨i',e⟩ := h.visit att after
  have d := h.highSignal ok e att
  exact ⟨i',e,by rwa [E.plain slot,E.plain (mt d.slot.mpr slot)],d⟩

theorem disclose (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (yes : (E.announce w i).present) :
    PairAt q q' j j' (E.closeAt w i) (E.closeAt v i') ∧
      SignalAt U ((j':Int)-j) (E.announce w i) (E.announce v i') := by
  obtain ⟨_,k,s⟩ := h.active ok e.left yes
  rwa [k.unique e] at s

theorem distant_slot (after : q≤i) (slot : (E.announce w i).isSlot)
    (pass : E.pilot.Qualified E.radius w i) :
    block (F.changed w) q+E.times.near<block (F.changed w) i ∧ r≤i := by
  obtain ⟨a,c,own,rfl,_⟩ := PortRef.Owned.spots (E.owns slot).2
  have u : block (F.changed w) q≤block (F.changed w) c.output :=
    (F.changed w).label_mono (Nat.le_trans after own.order)
  have d := Nat.lt_of_not_ge (fun b => h.horizon.old.barren a c own b (by omega) pass)
  exact ⟨d,h.horizon.laterSlot own d⟩

theorem qualify (e : PairAt q q' j j' i i') (slot : (E.announce w i).isSlot) :
    E.pilot.Qualified E.radius w i ↔ E.pilot.Qualified E.radius v i' := by
  obtain ⟨a,c,own,rfl,_⟩ := PortRef.Owned.spots (E.owns slot).2
  obtain ⟨_,_,_,z,_,_,u⟩ := h.owner own e.left
  rwa [z.unique e] at u


end HHSeam
end
end GSH.Mixed.Cold
