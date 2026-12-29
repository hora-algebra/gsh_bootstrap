module

public import GSH.Mixed.CommonSite
public import GSH.Mixed.Geom.SmoothTimeline

@[expose] public section

/-!
A comparison of two possible applications in the same
episode, through the canonical cut of a current live site.
The step after the most recent paid cut is unrestricted.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}


structure SmoothSite (F : Almanac T R s C L D) (r : Nat)
    (w v : Journal α M D g.d) (q : Nat) : Prop where
  first : Almanac.permitted L w
  second : Almanac.permitted L v
  same : Smooth R.letter (Journal.erase w) (Journal.erase v) q
  tags : ∀i, i≤q → (Journal.Paid w i ↔ Journal.Paid v i)
  here : Alive (F.changed w) q
  later : q<(F.changed v).bound
  pending : Pending w r
  following : Pending v r

theorem CommonSite.smooth (h : CommonSite F r w v q) : SmoothSite F r w v q :=
  ⟨h.first,h.second,h.same.smooth _,h.tags,h.here,h.later,h.pending,h.following⟩

namespace SmoothSite

variable (h : SmoothSite F r w v q)
include h

theorem raw : (F.line (Journal.erase w)).Exposed (F.line (Journal.erase v)) q :=
  Timeline.Smooth.exposed (A:=F.actual _ h.first) (B:=F.actual _ h.second)
    (P:=F.P) (o:=F.o _) (o':=F.o _) h.same h.here.1 h.later rfl rfl h.here.2

theorem now : (F.changed w).Exposed (F.changed v) q :=
  Journal.exposed h.raw h.tags

theorem symm : SmoothSite F r v w q :=
  ⟨h.second,h.first,h.same.symm,fun i l => (h.tags i l).symm,
    ⟨h.later,(h.now.same _ (Nat.le_refl _)).symm.trans h.here.2⟩,h.here.1,h.following,h.pending⟩

theorem same_block (le : i≤q) :
    block (F.changed w) i=block (F.changed v) i := h.now.label (h.now.pick 0) le

theorem same_visit (le : i≤q) :
    Attend (F.changed w) i ↔ Attend (F.changed v) i := attended_same h.now le

theorem cost (le : i≤q) :
    (F.line (Journal.erase w)).clock s.δ i=(F.line (Journal.erase v)).clock s.δ i :=
  h.raw.clock h.here.2 le

theorem follow (start : r≤i) (att : Attend (F.changed w) i)
    (earlier : block (F.changed w) i<block (F.changed w) q) :
    (F.line (Journal.erase w)).next i≤q := by
  obtain ⟨live,n,eq⟩ := att
  unfold block at earlier
  rw [(F.changed w).visit eq live] at earlier
  have lo := ((F.changed w).lt_label.mp earlier).1
  rw [Chart.step_succ,eq] at lo
  exact Nat.le_trans (Nat.le_of_eq ((h.pending.after _).successor start).symm) lo

theorem follows (start : r≤i) (att : Attend (F.changed w) i)
    (earlier : block (F.changed w) i<block (F.changed w) q) :
    (F.line (Journal.erase w)).next i=(F.line (Journal.erase v)).next i :=
  (h.raw.next (i:=i) (.inl rfl)).eq (h.follow start att earlier)

end SmoothSite
end
end GSH.Mixed.Cold
