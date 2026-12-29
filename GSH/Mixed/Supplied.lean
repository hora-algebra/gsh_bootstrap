module

public import GSH.Mixed.Elapsed

@[expose] public section

/-!
Past forecasts supplied by the last payment. A row entered
unconditionally remains a comparison even when its old owner
cannot pay. Age zero refers to the reserved row alone.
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

def slotRole : Finish p → Prop
  | .high .. => False
  | _ => True

def pastNeeded (K age : Nat) (f : Field p) (m : Message p) :=
  f.always ∨ (slotRole f.row.kind ↔ m.isSlot) ∨ K<age

def retained (h : Replacement p) (e : Nat) (f : Field p) :=
  (∃ k : Cell p, h.rows k=some f ∧ e=k.1.val+1) ∨
  (e=0 ∧ f.always ∧ h.dedicated=some f.row)

def archival (U : Beacon.Tables p) (K : Nat)
    (h : Replacement p) (origin : Int) (t : Nat) (m : Message p) :=
  ∀ e f, retained h e f → e+t≤capacity p → pastNeeded K (e+t) f m →
    ¬ U.channel.table.signed f.row.reveal (U.channel.table.offer origin m.column)

theorem archival_short (U : Beacon.Tables p) (K : Nat)
    (h : Replacement p) (origin : Int) (t : Nat) (m : Message p) :
    archival U K h origin (min (capacity p+1) t) m ↔ archival U K h origin t m := by
  by_cases l : t≤capacity p+1
  · rw [Nat.min_eq_right l]
  exact ⟨fun _ _ _ _ le => by omega,fun _ _ _ _ le => by omega⟩

namespace Ledger
variable (E : Ledger F) (h : Replacement p) (origin : Int)

def archive (w : Journal α M (Record D₀ M V b Aux) g.d) (r i : Nat) :=
  Almanac.permitted L w ∧ archival U E.times.near h origin
    (block (F.changed w) i-block (F.changed w) r) (E.announce w i)

theorem archive_arc : Arc (E.archive h origin) := by
  apply ((Arc.literal F.recorded.regular).two ((F.recorded.capped (capacity p+1)).two
    E.marked.right (archival U E.times.near h origin)) And).iff
  intro w r i _ _
  unfold archive capBlocks
  by_cases g : Almanac.permitted L w
  · rw [ite_eq_left g,archival_short]
  simp only [g,false_and]

variable {E}

theorem stable_archive (k : CommonSite F r w v q) (after : r≤i)
    (old : block (F.changed w) i+E.times.delay≤block (F.changed w) q) :
    E.archive h origin w r i ↔ E.archive h origin v r i := by
  have := E.times.lag
  have e := Nat.le_of_lt (CommonSite.is_after (w:=w) (F:=F) (i:=i) (q:=q) (by omega))
  simp only [archive,k.first,k.second,true_and,k.same_block e,
    k.same_block (Nat.le_trans after e),(E.agree_message k after old).1]

end Ledger
end
end GSH.Mixed.Cold
