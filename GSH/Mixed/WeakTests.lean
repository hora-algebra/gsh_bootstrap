module

public import GSH.Mixed.Complaints

@[expose] public section

/-! The two marked tests implement the actual ordinary
weak conditions at every uniquely owned slot. -/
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

def Previous (F : Almanac T R s C L (Record D₀ M V b Aux)) (m : Nat)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (a c : PortRef α M V D₀ b Aux g.d) :=
  ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (Journal.erase w) →
    z.output<a.output → block (F.changed w) a.output≤block (F.changed w) z.output+m →
      U.past (a.item c).goal z.back

def Following (F : Almanac T R s C L (Record D₀ M V b Aux)) (m : Nat)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (a c : PortRef α M V D₀ b Aux g.d) :=
  ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (Journal.erase w) →
    c.output<z.output → block (F.changed w) z.output≤block (F.changed w) c.output+m →
      U.tests (a.item c).goal z.ahead

variable (F) (m : Nat)
variable (ok : permitted L w) (e : a.Own c L (Journal.erase w))
include ok e

theorem test_past : F.PastReady m w a.output ↔ F.Previous m w a c := by
  have pos : 0<L := by have := F.opening_size;omega
  have signed (z : PortRef α M V D₀ b Aux g.d) :
      U.past (a.item c).goal z.back ↔
      U.past (a.norm.blend c.norm).goal z.norm.back := by
    rw [e.blend pos]
    exact (a.norm_ok.target c.norm_ok).past z.norm_ok.past
  constructor
  · intro good z z0 lt close
    apply (signed z).mpr
    apply Classical.byContradiction
    intro clash
    exact good ⟨_,Nat.le_of_lt lt,ok,lt,close,_,_,_,z0.norm pos,e.folded F.opening_size,clash⟩
  rintro good ⟨k,_,_,lt,close,z,r,y,x,u,clash⟩
  obtain ⟨j,v,rfl,rfl⟩ := PortRef.reads_norm x
  rw [e.folded F.opening_size] at u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
  exact clash ((signed j).mp (good _ v lt close))

theorem test_future : F.FutureReady m w c.output ↔ F.Following m w a c := by
  have pos : 0<L := by have := F.opening_size;omega
  have signed (z : PortRef α M V D₀ b Aux g.d) :
      U.tests (a.item c).goal z.ahead ↔
      U.tests (a.norm.blend c.norm).goal z.norm.ahead := by
    rw [e.blend pos]
    exact (a.norm_ok.target c.norm_ok).tests z.norm_ok.future
  constructor
  · intro good z z0 lt close
    have bound := z0.long.2.1
    rw [Journal.erase_head] at bound
    apply (signed z).mpr
    apply Classical.byContradiction
    intro clash
    exact good ⟨_,Nat.le_of_lt lt,bound,ok,lt,close,_,_,_,e.recorded F.opening_size,
      z0.norm pos,clash⟩
  rintro good ⟨k,_,_,_,lt,close,r,y,z,u,x,clash⟩
  obtain ⟨j,v,rfl,rfl⟩ := PortRef.reads_norm x
  rw [e.recorded F.opening_size] at u
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj u)
  exact clash ((signed j).mp (good _ v lt close))

end Almanac
end
end GSH.Mixed.Cold
