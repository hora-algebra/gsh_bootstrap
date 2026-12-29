module

public import GSH.PortEcho.Arrival
public import GSH.Mixed.Queue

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

open GSH.Beacon
open Mix.Residues
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}

namespace Archive
def realRow (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (i : Nat) (u : Beacon.Past p) :=
  (Almanac.permitted L w ∧ Attend (F.changed w) i ∧ u=E.voice.row (erase w) i) ∨
  (∃ z : PortRef A M V D b Aux g.d, PortRef.normalized L (erase w) i=some z ∧ u=z.row)

theorem markedRows (E : Ledger F) : Marked (realRow E) := by
  apply ((F.recorded.attended.two E.voice.readRow.erase Prod.mk).two F.raw
    (fun a v r => (a.1 ∧ r=a.2) ∨
      ∃ z : PortRef A M V D b Aux g.d, v=some z ∧ r=z.row)).congr
  intro _ _
  funext u
  dsimp only [realRow]
  rw [and_assoc]

theorem actualRow (ok : Almanac.permitted L w) (d : Beacon.Past p) :
    realRow E w i d ↔ looks E w i d := by
  unfold realRow looks
  simp only [ok,true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨z,found,rfl⟩
    obtain ⟨a,yes,rfl,rfl⟩ := PortRef.reads_norm found
    exact ⟨_,yes,rfl,rfl⟩
  rintro ⟨a,yes,rfl,rfl⟩
  exact ⟨_,yes.norm F.length_pos,rfl⟩

theorem barred (E : Ledger F) :
    Arc (fun w k i => Almanac.permitted L w ∧ k<i ∧ ¬avoid E w i k (E.announce w i)) := by
  have a := (F.recorded.near (capacity p)).two (F.recorded.near E.times.near) Prod.mk
  have b := (markedRows E).left.two E.marked.right Prod.mk
  apply (((Arc.literal F.recorded.regular).two Arc.positive Prod.mk).two (a.two b Prod.mk)
    (fun e g => e.1 ∧ e.2 ∧ ¬∀ a, g.2.1 a → g.1.1 →
      ((slotRole a.kind ↔ g.2.2.isSlot) ∨ ¬g.1.2) → ¬Beacon.Signed U a g.2.2.column)).iff
  intro w k i _ _
  by_cases ok : Almanac.permitted L w
  · simp only [avoid,actualRow ok,ok,true_and,Nat.not_le]
  simp [ok]


theorem archiveRecord (E : Ledger F) (h : Replacement p) :
    Arc (fun w r i => E.archive h r w r i) := by
  apply ((Arc.literal F.recorded.regular).two ((Marked.position U.pos).left.two
    ((F.recorded.capped (capacity p+1)).two E.marked.right Prod.mk)
    (fun o s => archival U E.times.near h o s.1 s.2)) And).iff
  intro w r i _ _
  unfold Ledger.archive capBlocks
  by_cases ok : Almanac.permitted L w
  · have change : EqAt U 0 ((r:Int)%U.total) r :=
      EqAt.zero.mpr (Int.emod_emod _ _)
    rw [ite_eq_left ok,archival_short]
    simp only [archival,move_offer change (show ColumnsAt U 0 (E.announce w i).column _
      from rfl)]
  simp only [ok,false_and]

theorem arcAllowed (E : Ledger F) (h : Replacement p) :
    Arc (fun w r i => Almanac.permitted L w ∧ allows E h w r i (E.announce w i)) := by
  have test := (Arc.positive.map (fun _ => True)).between (barred E)
  apply ((archiveRecord E h).two test (fun g e => g ∧ ¬e)).iff
  intro w r i _ _
  constructor
  · rintro ⟨⟨ok,a⟩,b⟩
    exact ⟨ok,a,fun k l t => Classical.byContradiction fun c =>
      b ⟨k,l,Nat.le_of_lt t,trivial,ok,t,c⟩⟩
  rintro ⟨ok,a,b⟩
  exact ⟨⟨ok,a⟩,fun ⟨k,l,_,_,_,t,c⟩ => c (b k l t)⟩

end Archive

end
end GSH.Mixed.Cold

