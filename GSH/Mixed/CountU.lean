module

public import GSH.Mixed.Debit

@[expose] public section

/-!
The first counting visit of a left-only declaration can be
several visits beyond its slot. The wait is evaluated in the
current real visit list. Its entire prefix is exposed whenever
a candidate is still in the election at a later ordinary hit.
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

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

namespace Almanac
variable (F) (S : Station K P)

def uRank := requestedRank p s.δ F.line (F.uReady S) (F.uFirst S)

theorem u_rank : Arc (F.uRank S) :=
  F.cold.toTiming.requested p s.δ (F.u_arc S)
    (fun _ _ ok => ⟨ok.1,Nat.le_of_lt (F.u_strict S ok)⟩)

def Counts (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  permitted L w ∧ Attend (F.changed w) j ∧ i≤j ∧
    ¬∃ k, i≤k ∧ k<j ∧ Attend (F.changed w) k

theorem counts_arc : Arc F.Counts := by
  apply F.recorded.attended.right.first.iff
  intro w i j l _
  constructor
  · rintro ⟨⟨g,a⟩,no⟩
    exact ⟨g,a,l,fun ⟨k,z,y,n⟩ => no ⟨k,z,y,g,n⟩⟩
  rintro ⟨g,a,_,no⟩
  exact ⟨⟨g,a⟩,fun ⟨k,z,y,_,n⟩ => no ⟨k,z,y,n⟩⟩

variable {F}

theorem Counts.unique (a : F.Counts w i j) (b : F.Counts w i k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|e|l
  · exact (b.2.2.2 ⟨j,a.2.2.1,l,a.2.1⟩).elim
  · exact e
  exact (a.2.2.2 ⟨k,b.2.2.1,l,b.2.1⟩).elim

theorem Counts.transfer (a : F.Counts w i j) (h : CommonSite F r w v q) (le : j≤q) :
    F.Counts v i j :=
  ⟨h.second,(h.same_visit le).mp a.2.1,a.2.2.1,
    fun ⟨k,g,y,n⟩ => a.2.2.2 ⟨k,g,y,(h.same_visit (by omega)).mpr n⟩⟩

variable (F)

def uArrives (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  F.uReady S (erase w) i ∧ F.Counts w (F.uFirst S (erase w) i) j

theorem u_arrives : Arc (F.uArrives S) := by
  apply ((F.u_arc S).erase.between F.counts_arc).iff
  intro w i j _ _
  constructor
  · rintro ⟨_,_,_,⟨ok,rfl⟩,h⟩;exact ⟨ok,h⟩
  rintro ⟨ok,h⟩
  exact ⟨_,Nat.le_of_lt (F.u_strict S ok),h.2.2.1,⟨ok,rfl⟩,h⟩

def uTimely (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :=
  F.uArrives S w i j ∧ block (F.changed w) j≤block (F.changed w) i+1000 ∧
    (F.line (erase w)).clock s.δ j ≤ (F.line (erase w)).clock s.δ i+1000*s.δ

theorem u_timely : Arc (F.uTimely S) := by
  apply ((F.u_arrives S).two
    ((F.recorded.near 1000).two (F.cold.toTiming.within s.δ (1000*s.δ)).erase And) And).iff
  intro w i j _ _
  exact ⟨fun ⟨z,⟨_,e⟩,_,l⟩ => ⟨z,e,l⟩,fun ⟨z,e,l⟩ => ⟨z,⟨z.1.1,e⟩,z.1.1,l⟩⟩

variable {F S}

namespace uTimely
variable (e : F.uTimely S w i j)
include e

theorem bounds : i<F.uFirst S (erase w) i ∧ F.uFirst S (erase w) i≤j :=
  ⟨F.u_strict S e.1.1,e.1.2.2.2.1⟩

theorem shared (h : CommonSite F r w v q) (le : j≤q) :
    F.Announced S (erase w) (erase v) i :=
  ⟨e.1.1,h.second,h.same.shorter (Nat.le_trans e.bounds.2 le),
    Nat.lt_of_le_of_lt (Nat.le_trans e.bounds.2 le) h.later⟩

theorem transfer (h : CommonSite F r w v q) (le : j≤q) : F.uTimely S v i j := by
  have hi := Nat.le_trans (Nat.le_of_lt e.bounds.1) (Nat.le_trans e.bounds.2 le)
  have x := e.shared h le
  refine ⟨⟨x.ready,?_⟩,?_,?_⟩
  · rw [←x.first];exact e.1.2.transfer h le
  · rw [←h.same_block le,←h.same_block hi];exact e.2.1
  rw [←h.cost le,←h.cost hi];exact e.2.2

theorem same_rank (h : CommonSite F r w v q) (le : j≤q) :
    F.uRank S (erase w) i j=F.uRank S (erase v) i j := by
  have x := e.shared h le
  unfold uRank requestedRank
  rw [ite_eq_left x.ok,ite_eq_left x.ready,←x.first]
  exact lineRank_stable p h.raw h.here.2 (Nat.le_trans e.bounds.2 le) le

end uTimely
end Almanac
end
end GSH.Mixed.Cold
