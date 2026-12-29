module

public import GSH.PortEcho.Shelf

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

namespace Archive

theorem recent_arc (E : Ledger F) (e : Nat) (f : Field p) :
    Arc (fun w i j => Almanac.permitted L w ∧
      ∃ v, batch E w i j e v ∧ localField j v=f) := by
  have rows := (F.recorded.attended.two E.voice.readRow.erase Prod.mk).two
    F.raw Prod.mk
  have test := rows.left.two (Marked.position U.pos).right
    (fun r j => (r.1.1 ∧ localField j r.1.2=f) ∨
      (∃ a : PortRef A M V D b Aux g.d, r.2=some a ∧ localField j a.row=f))
  have live := ((F.recorded.clock_age e).two Arc.positive And).two test And
  apply ((Arc.positive.map (fun _ => True)).between live).iff
  intro w i j _ _
  simp only [local_eq]
  constructor
  · rintro ⟨k,lo,_,_,⟨⟨ok,age⟩,lt⟩,(⟨⟨_,now⟩,here⟩|⟨a,found,here⟩)⟩
    · exact ⟨ok,_,⟨_,lo,lt,age,.inl ⟨now,rfl⟩⟩,here⟩
    obtain ⟨v,known,rfl,rfl⟩ := PortRef.reads_norm found
    exact ⟨ok,_,⟨_,lo,lt,age,.inr ⟨_,known,rfl,rfl⟩⟩,here⟩
  rintro ⟨ok,_,⟨k,lo,lt,age,hs⟩,here⟩
  refine ⟨_,lo,Nat.le_of_lt lt,trivial,⟨⟨ok,age⟩,lt⟩,?_⟩
  rcases hs with ⟨now,rfl⟩|⟨a,kno,rfl,rfl⟩
  · exact .inl ⟨⟨ok,now⟩,here⟩
  exact .inr ⟨_,kno.norm F.length_pos,here⟩

theorem stored (E : Ledger F) :
    Arc (fun w r q h k x => Almanac.permitted L w ∧ projection E w h r q k x) := by
  apply Arc.families (replacement p)
  intro h
  apply Arc.families (Listed.fin _)
  intro e
  apply Arc.families (field p)
  intro x
  apply ((deposited_arc F h e.val x).two (recent_arc E e.val x) Or).iff
  intro w i j _ _
  exact and_or_left.symm

theorem record (E : Ledger F) :
    Arc (fun w r q (u : Start p M V) k x =>
      Almanac.permitted L w ∧ projection E w u.past r q k x) :=
  (stored E).map fun h (u : Start p M V) => h u.past

end Archive

end
end GSH.Mixed.Cold

