module

public import GSH.PortQueue.Region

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

namespace Queue

theorem expects_view (E : Ledger F) (d : EarlierOrder p M V) (x : Message p)
    (q age : Nat) :
    expects U E.times ((q:Int)%U.total).toNat d x (min d.finish.val age) ↔
      expects U E.times q d x age := by
  have shift : EqAt U 0 ((q:Int)%U.total).toNat q := by
    rw [EqAt.zero,Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt U.pos)),Int.emod_emod]
  have row := Archive.move_offer shift (show ColumnsAt U 0 x.column x.column from rfl)
  have active : d.finish.val≤E.times.near+min d.finish.val age ↔
      d.finish.val≤E.times.near+age := by omega
  have life : d.finish.val≤d.life.val+min d.finish.val age ↔
      d.finish.val≤d.life.val+age := by omega
  simp only [expects,row,active,life]

theorem objection (E : Ledger F) (d : EarlierOrder p M V) :
    Arc (fun w i q => Almanac.permitted L w ∧ i<q ∧ ¬expects U E.times q d (E.announce w i)
      (block (F.changed w) q-block (F.changed w) i)) := by
  have view := (Marked.position U.pos).right.two
    (E.marked.left.two (F.recorded.capped d.finish.val) Prod.mk)
    (fun x m => expects U E.times x.toNat d m.1 m.2)
  apply (((Arc.literal F.recorded.regular).two Arc.positive Prod.mk).two view
    (fun p r => p.1 ∧ p.2 ∧ ¬r)).iff
  intro w i q _ _
  by_cases ok : Almanac.permitted L w
  · simp only [capBlocks,ok,ite_true,expects_view E]
  simp [ok]

theorem signs (E : Ledger F) (d : EarlierOrder p M V) :
    Arc (fun w j q => Almanac.permitted L w ∧ signed E w q j d) := by
  have scope : Arc (fun (_ : Journal A M (Record D M V b Aux) g.d) j i =>
      j<i ∨ j=i ∧ d.role=.old) := by
    apply (Arc.positive.map (fun t => t ∨ ¬t ∧ d.role=.old)).iff
    intro _ j i lo _
    exact or_congr Iff.rfl (and_congr (by omega) Iff.rfl)
  apply ((Arc.literal F.recorded.regular).two (scope.between (objection E d))
    (fun ok hit => ok ∧ ¬hit)).iff
  intro w i q _ _
  constructor
  · rintro ⟨ok,no⟩
    refine ⟨ok,fun j enough early => Classical.byContradiction fun bad => ?_⟩
    exact no ⟨j,by rcases enough with e | ⟨e,_⟩ <;> omega,
      Nat.le_of_lt early,enough,ok,early,bad⟩
  rintro ⟨ok,good⟩
  exact ⟨ok,fun ⟨j,_,_,enough,_,early,bad⟩ => bad (good j enough early)⟩

end Queue

end
end GSH.Mixed.Cold

