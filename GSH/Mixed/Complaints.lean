module

public import GSH.Mixed.Partner

@[expose] public section

/-!
Every raw active end remains a comparison partner, regardless
of ownership or later payment. The two tests are bounded
using visit labels and the actual end of a pair.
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


namespace Almanac
variable (F) (m : Nat)

def earlier (w : Journal α M (Record D₀ M V b Aux) g.d) (k i : Nat) : Prop :=
  permitted L w ∧ k<i ∧ block (F.changed w) i≤block (F.changed w) k+m ∧
  ∃ z a c : PortRef α M V D₀ b Aux g.d,
    PortRef.normalized L (Journal.erase w) k=some z ∧
    PortRef.folded L (Journal.erase w) i=some (a,c) ∧
    ¬U.past (a.blend c).goal z.back

def later (w : Journal α M (Record D₀ M V b Aux) g.d) (j k : Nat) : Prop :=
  permitted L w ∧ j<k ∧ block (F.changed w) k≤block (F.changed w) j+m ∧
  ∃ a c z : PortRef α M V D₀ b Aux g.d,
    PortRef.recorded L (Journal.erase w) j=some (a,c) ∧
    PortRef.normalized L (Journal.erase w) k=some z ∧
    ¬U.tests (a.blend c).goal z.ahead

include F
theorem opening_size : 3*g.d<L := by
  have := F.space.facts
  omega

theorem spots : Arc (fun w : Journal α M (Record D₀ M V b Aux) g.d =>
    PortRef.Owned L (Journal.erase w)) :=
  (PortRef.owned (d:=g.d) F.ha F.hm F.hd (by have := F.space.facts;omega)).erase

theorem raw : Marked (fun w : Journal α M (Record D₀ M V b Aux) g.d =>
    PortRef.normalized L (Journal.erase w)) :=
  (PortRef.finite (d:=g.d) F.ha F.hm F.hd (by have := F.space.facts;omega)).erase

theorem opening : Marked (fun w : Journal α M (Record D₀ M V b Aux) g.d =>
    PortRef.folded L (Journal.erase w)) :=
  (PortRef.package (d:=g.d) F.ha F.hm F.hd F.opening_size).erase

theorem ending : Marked (fun w : Journal α M (Record D₀ M V b Aux) g.d =>
    PortRef.recorded L (Journal.erase w)) :=
  (PortRef.adjacent (d:=g.d) F.ha F.hm F.hd F.opening_size).erase

theorem earlyTest : Arc (F.earlier m) := by
  apply (((F.recorded.near m).two Arc.positive And).two
    (F.raw.left.two F.opening.right (fun r l =>
      ∃ z a c : PortRef α M V D₀ b Aux g.d, r=some z ∧ l=some (a,c) ∧
        ¬U.past (a.blend c).goal z.back)) And).iff
  intro w i j _ _
  exact ⟨fun ⟨⟨⟨g,n⟩,o⟩,m⟩ => ⟨g,o,n,m⟩,fun ⟨g,o,n,m⟩ => ⟨⟨⟨g,n⟩,o⟩,m⟩⟩

theorem lateTest : Arc (F.later m) := by
  apply (((F.recorded.near m).two Arc.positive And).two
    (F.ending.left.two F.raw.right (fun r l =>
      ∃ a c z : PortRef α M V D₀ b Aux g.d, r=some (a,c) ∧ l=some z ∧
        ¬U.tests (a.blend c).goal z.ahead)) And).iff
  intro w i j _ _
  exact ⟨fun ⟨⟨⟨g,n⟩,o⟩,m⟩ => ⟨g,o,n,m⟩,fun ⟨g,o,n,m⟩ => ⟨⟨⟨g,n⟩,o⟩,m⟩⟩

def PastReady (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat) :=
  ¬∃ k, k≤i ∧ F.earlier m w k i

def FutureReady (w : Journal α M (Record D₀ M V b Aux) g.d) (j : Nat) :=
  ¬∃ k, j≤k ∧ k≤headAt w ∧ F.later m w j k

theorem marked_past : Marked (F.PastReady m) := (F.earlyTest m).before.map Not

theorem marked_future : Marked (F.FutureReady m) := (F.lateTest m).after.map Not

end Almanac
end
end GSH.Mixed.Cold
