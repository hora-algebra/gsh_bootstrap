module

public import GSH.Mixed.WeakTests

@[expose] public section

/-!
The weak qualification of a raw low slot is tested once, on
the ordinary continuation. The pilot module provides its own
addresses and availability checks. The actual comparisons,
pairing, and reserve through the closing point are enforced here.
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}


structure Pilots (F : Almanac T R s C L (Record D₀ M V b Aux)) where
  eligible : Journal α M (Record D₀ M V b Aux) g.d → Nat → Prop
  regular : Marked eligible
  lag : Nat
  stable : ∀ {r w v q a c}, CommonSite F r w v q →
    PortRef.Own a c L (Journal.erase w) → r≤a.output →
    block (F.changed w) a.output+lag≤block (F.changed w) q →
      (eligible w a.output ↔ eligible v a.output)

namespace Pilots
variable (P : Pilots F) (m : Nat)

def Qualified (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) :=
  P.eligible w i ∧ F.PastReady m w i ∧
    ∃ j, PortRef.Owned L (Journal.erase w) i j ∧ F.FutureReady m w j ∧
      block (F.changed w) j+2*m≤block (F.changed w) (headAt w) ∧
      Almanac.permitted L w

def TrueAt (w : Journal α M (Record D₀ M V b Aux) g.d)
    (a c : PortRef α M V D₀ b Aux g.d) :=
  P.eligible w a.output ∧ F.Previous m w a c ∧ F.Following m w a c ∧
    block (F.changed w) c.output+2*m≤block (F.changed w) (headAt w)

theorem marked : Marked (P.Qualified m) := by
  have e := F.spots.two ((F.marked_future m).two ((F.recorded.blocks (2*m)).finalAt) And).right And
  apply (P.regular.two ((F.marked_past m).two e.after And) And).iff
  intro w i _
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨j,_,_,k,v,g,r⟩
    exact ⟨j,k,v,r,g⟩
  rintro ⟨j,k,v,r,g⟩
  obtain ⟨l,h⟩ := PortRef.Owned.order k
  rw [Journal.erase_head] at h
  exact ⟨j,l,h,k,v,g,r⟩

theorem actual (ok : Almanac.permitted L w) (e : a.Own c L (Journal.erase w)) :
    P.Qualified m w a.output ↔ P.TrueAt m w a c := by
  unfold Qualified TrueAt
  rw [F.test_past m ok e,←F.test_future m ok e]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨j,k,g,r,_⟩
    rw [e.owned.unique F.opening_size k] at g r
    exact ⟨g,r⟩
  · rintro ⟨g,r⟩
    exact ⟨_,e.owned,g,r,ok⟩

end Pilots
end
end GSH.Mixed.Cold
