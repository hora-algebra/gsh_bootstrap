module

public import GSH.Mixed.Qualified

@[expose] public section

/-!
Disclosure of weak readings at a possible payment. Neither
another low's own qualification nor any future application of
it is used to evaluate a comparison.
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


namespace CommonSite
variable (h : CommonSite F r w v q) {P : Pilots F}

include h

theorem past_weak (early : a.output<q) (k : F.Previous m w a c) : F.Previous m v a c := by
  intro z z0 before le
  have b := Nat.lt_trans before early
  apply k z (z0.from_past h.same.symm b) before
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_of_lt b)]
  exact le

theorem next_weak (early : c.output<q)
    (room : block (F.changed w) c.output+m<block (F.changed w) q)
    (k : F.Following m w a c) : F.Following m v a c := by
  intro z z0 after le
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_refl _)] at room
  have b := is_after (w:=v) (F:=F) (i:=z.output) (q:=q) (by omega)
  apply k z (z0.from_past h.same.symm b) after
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_of_lt b)]
  exact le

theorem active (u : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (time : block (F.changed w) a.output+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) a.output+P.lag≤block (F.changed w) q)
    (yes : P.TrueAt m w a c) : P.TrueAt m v a c := by
  have b := h.resolved u after (by omega)
  have a0 := Nat.lt_of_le_of_lt u.order b
  have before := u.span F h.first h.pending after
  refine ⟨(P.stable h u after lag).mp yes.1,h.past_weak a0 yes.2.1,
    h.next_weak b (by omega) yes.2.2.1,?_⟩
  have last : q≤headAt v := by
    rw [←Journal.erase_head]
    exact h.same.lengths.2
  have ended : block (F.changed v) q≤block (F.changed v) (headAt v) :=
    (F.changed v).label_mono last
  rw [h.same_block (Nat.le_of_lt b)] at before
  rw [h.same_block (Nat.le_refl _)] at time
  omega

theorem qualifies (after : r≤i)
    (time : block (F.changed w) i+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) i+P.lag≤block (F.changed w) q)
    (yes : P.Qualified m w i) : P.Qualified m v i := by
  obtain ⟨_,k,_⟩ := yes.2.2
  obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots k
  have k' := h.owns u after (by omega)
  exact (P.actual m h.second k').mpr (h.active u after time lag ((P.actual m h.first u).mp yes))

theorem qualified (after : r≤i)
    (time : block (F.changed w) i+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) i+P.lag≤block (F.changed w) q) :
    P.Qualified m w i ↔ P.Qualified m v i := by
  refine ⟨h.qualifies after time lag,?_⟩
  have e := is_after (w:=w) (F:=F) (q:=q) (i:=i) (by omega)
  rw [h.same_block (Nat.le_of_lt e),h.same_block (Nat.le_refl _)] at time lag
  exact h.symm.qualifies after time lag

end CommonSite
end
end GSH.Mixed.Cold
