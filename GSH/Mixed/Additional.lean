module

public import GSH.Mixed.Supplied

@[expose] public section

/-!
Raw low rows are retained even if their owners do not survive.
This covers a provisional U whose potential mate comes after a
restart. Raw rows prior to the current segment of launches belong
to the supplied history instead.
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

namespace Ledger
variable (E : Ledger F)

def obstruction (w : Journal α M (Record D₀ M V b Aux) g.d) (k i : Nat) :=
  Almanac.permitted L w ∧ k<i ∧
  block (F.changed w) i≤block (F.changed w) k+capacity p ∧
  ((E.announce w i).isSlot ∨ block (F.changed w) k+E.times.near<block (F.changed w) i) ∧
  ∃ a : PortRef α M V D₀ b Aux g.d, PortRef.normalized L (erase w) k=some a ∧
    Beacon.Signed U a.row (E.announce w i).column

theorem obstruction_arc : Arc E.obstruction := by
  have a := ((F.recorded.near (capacity p)).two Arc.positive And).two
    ((F.recorded.near E.times.near).two E.marked.right
      (fun n x => x.isSlot ∨ ¬n)) And
  have b₀ := F.raw.left.two E.marked.right (fun c x =>
    ∃ a : PortRef α M V D₀ b Aux g.d, c=some a ∧ Beacon.Signed U a.row x.column)
  apply (a.two b₀ And).iff
  intro w k i _ _
  by_cases g : Almanac.permitted L w
  · simp only [obstruction,g,true_and,Nat.not_le]
    exact ⟨fun ⟨⟨⟨u,v⟩,x⟩,y⟩ => ⟨v,u,x,y⟩,fun ⟨v,u,x,y⟩ => ⟨⟨⟨u,v⟩,x⟩,y⟩⟩
  simp only [obstruction,g,false_and]

variable {E}

theorem obstruction_iff (h : CommonSite F r w v q) (after : r≤i)
    (old : block (F.changed w) i+E.times.delay≤block (F.changed w) q) (le : k≤i) :
    E.obstruction w k i ↔ E.obstruction v k i := by
  have := E.times.lag
  have e := CommonSite.is_after (w:=w) (F:=F) (i:=i) (q:=q) (by omega)
  have z := Nat.lt_of_le_of_lt le e
  simp only [obstruction,h.first,h.second,true_and,h.same_block (Nat.le_of_lt e),
    h.same_block (Nat.le_of_lt z),(E.agree_message h after old).1,
    PortRef.normalized,PortRef.fixed h.same z F.length_pos]

variable (E) (supply : Replacement p) (origin : Int)

def permittedStart (w : Journal α M (Record D₀ M V b Aux) g.d) (r i : Nat) :=
  E.archive supply origin w r i ∧ ¬∃ k, r≤k ∧ k≤i ∧ E.obstruction w k i

theorem licensed : Arc (E.permittedStart supply origin) := by
  apply ((E.archive_arc supply origin).two
    ((Arc.positive.map (fun _ => True)).between E.obstruction_arc)
    (fun x y => x ∧ ¬y)).iff
  intro w r i _ _
  simp [permittedStart]

def gate (m : Nat) (lim : E.times.delay≤m) : Screening F m where
  pass := E.permittedStart supply origin
  finite := E.licensed supply origin
  stable := by
    intro r w v q i h after old u
    have early : block (F.changed w) i+E.times.delay≤block (F.changed w) q := by omega
    refine ⟨(stable_archive supply origin h after early).mp u.1,?_⟩
    rintro ⟨k,l,e,x⟩
    exact u.2 ⟨k,l,e,(obstruction_iff h after early e).mpr x⟩

end Ledger
end
end GSH.Mixed.Cold
