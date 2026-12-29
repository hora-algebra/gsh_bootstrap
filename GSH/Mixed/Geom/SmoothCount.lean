module

public import GSH.Mixed.Geom.SmoothArchive
public import GSH.Mixed.Geom.SmoothAnnounced
public import GSH.Mixed.Geom.SmoothExact

@[expose] public section

/-! Angular addresses and genuine observer debits are fixed by
the exposed side before a high site. -/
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
theorem Counts.smooth_transfer (a : F.Counts w i j) (h : SmoothSite F r w v q) (le : j≤q) :
    F.Counts v i j :=
  ⟨h.second,(h.same_visit le).mp a.2.1,a.2.2.1,
    fun ⟨k,g,y,n⟩ => a.2.2.2 ⟨k,g,y,(h.same_visit (by omega)).mpr n⟩⟩


namespace uTimely
variable (e : F.uTimely S w i j)
include e
theorem smooth_shared (h : SmoothSite F r w v q) (le : j≤q) :
    F.SmoothAnnounced S (erase w) (erase v) i :=
  ⟨e.1.1,h.second,h.same.shorter (Nat.le_trans e.bounds.2 le),
    Nat.lt_of_le_of_lt (Nat.le_trans e.bounds.2 le) h.later⟩

theorem smooth_transfer (h : SmoothSite F r w v q) (le : j≤q) : F.uTimely S v i j := by
  have hi := Nat.le_trans (Nat.le_of_lt e.bounds.1) (Nat.le_trans e.bounds.2 le)
  have x := e.smooth_shared h le
  refine ⟨⟨x.ready,?_⟩,?_,?_⟩
  · rw [←x.first];exact e.1.2.smooth_transfer h le
  · rw [←h.same_block le,←h.same_block hi];exact e.2.1
  rw [←h.cost le,←h.cost hi];exact e.2.2

theorem smooth_rank (h : SmoothSite F r w v q) (le : j≤q) :
    F.uRank S (erase w) i j=F.uRank S (erase v) i j := by
  have x := e.smooth_shared h le
  unfold uRank requestedRank
  rw [ite_eq_left x.ok,ite_eq_left x.ready,←x.first]
  exact lineRank_stable p h.raw h.here.2 (Nat.le_trans e.bounds.2 le) le

end uTimely

end Almanac
namespace SmoothSite

theorem same_post (h : SmoothSite F r w v q) (e : i≤q) :
    portPost (F.line (erase w)) i=portPost (F.line (erase v)) i := by
  have l := (search (F.line (erase w)).site (F.line (erase w)).bound i).least q
    e h.here.1 h.here.2
  change (F.line (erase w)).pick i≤q at l
  have a := (h.raw.pick i).eq l
  unfold portPost
  rw [ite_eq_left (Nat.lt_of_le_of_lt l (show q<(F.line (erase w)).bound from h.here.1)),
    ←a,ite_eq_left (Nat.lt_of_le_of_lt l (show q<(F.line (erase v)).bound from h.later))]

theorem same_arrival (h : SmoothSite F r w v q) (x : a.Own c L (erase w))
    (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    F.vArrives w a.output j ↔ F.vArrives v a.output j := by
  rw [Almanac.v_spec x,Almanac.v_spec (h.owns x after old),
    h.same_post (Nat.le_of_lt (h.resolved x after old))]
  simp only [h.first,h.second]


end SmoothSite
theorem SmoothSite.debit (h : SmoothSite F r w v q) (ready : West.Ready S s step)
    (u : a.Known L (erase w)) (early : a.output<q) :
    F.debit S reg step (erase w) a.output=F.debit S reg step (erase v) a.output := by
  have lo := Nat.le_of_lt early
  have x := Nat.le_trans (u.halt F.space).2 lo
  have k : F.Together a (erase w) (erase v) :=
    ⟨h.first,h.second,u,u.from_smooth h.same early,u.past_of_smooth h.same early,
      Nat.le_trans x (Nat.le_of_lt h.here.1),Nat.le_trans x (Nat.le_of_lt h.later)⟩
  exact k.same_debit ready


end
end GSH.Mixed.Cold
