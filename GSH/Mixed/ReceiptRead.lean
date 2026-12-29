module

public import GSH.Mixed.Reach

@[expose] public section

/-!
The notice at any letter gap before a possible current application.
At an open port the initial column is already disclosed even when
a second port may still join it. A high announcement need not be
disclosed through the current visit block.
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

open Almanac
namespace Ledger
variable (E : Ledger F)


variable (h : CommonSite F r w v q)
include h

theorem agree_open (lt : i<q) (k : (E.announce w i).isSlot) :
    (E.announce v i).isSlot ∧ (E.announce w i).column=(E.announce v i).column := by
  obtain ⟨_,o⟩ := E.owns k
  obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots o
  obtain ⟨d,u'⟩ := (h.opening u.start lt).holds
  rw [(E.low_at h.first u).1,(E.low_at h.second u').1]
  exact ⟨trivial,rfl⟩

theorem agree_slots (lt : i<q) :
    (E.announce w i).isSlot ↔ (E.announce v i).isSlot :=
  ⟨fun k => (E.agree_open h lt k).1,fun k => (E.agree_open h.symm lt k).1⟩

theorem agree_high (after : r≤i) (k : ¬(E.announce w i).isSlot)
    (old : block (F.changed w) i<block (F.changed w) q) :
    E.announce w i=E.announce v i := by
  have l := CommonSite.is_after (F:=F) (w:=w) old
  by_cases a : Attend (F.changed w) i
  · obtain ⟨m,n⟩ := E.voice.fixed h after a old
    rw [E.high_at h.first a,E.high_at h.second ((h.same_visit (Nat.le_of_lt l)).mp a),m,n]
  · rw [E.quiet k a,E.quiet ((not_congr (E.agree_slots h l)).mp k)
      ((not_congr (h.same_visit (Nat.le_of_lt l))).mp a)]

theorem agree_column (after : r≤i) (before : i<q)
    (shown : (E.announce w i).isSlot ∨ block (F.changed w) i<block (F.changed w) q) :
    (E.announce w i).present=(E.announce v i).present ∧
      (E.announce w i).column=(E.announce v i).column := by
  by_cases k : (E.announce w i).isSlot
  · obtain ⟨t,l⟩ := E.agree_open h before k
    exact ⟨propext ⟨fun _ => E.nonempty t,fun _ => E.nonempty k⟩,l⟩
  rw [E.agree_high h after k (shown.resolve_left k)]
  exact ⟨rfl,rfl⟩

theorem agree_message (after : r≤i)
    (old : block (F.changed w) i+E.times.delay≤block (F.changed w) q) :
    E.announce w i=E.announce v i ∧ E.closeAt w i=E.closeAt v i ∧ E.closeAt w i<q := by
  have := E.first
  have := E.wait
  have early := CommonSite.is_after (F:=F) (w:=w) (i:=i) (q:=q) (by omega)
  by_cases k : (E.announce w i).isSlot
  · obtain ⟨_,o⟩ := E.owns k
    obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots o
    have m := h.owns u after (by omega)
    obtain ⟨l,j⟩ := E.low_at h.first u
    obtain ⟨l',j'⟩ := E.low_at h.second m
    rw [l,l',j,j',propext (h.qualified (P:=E.pilot) (m:=E.radius) after (by omega) (by omega))]
    exact ⟨rfl,rfl,h.resolved u after (by omega)⟩
  rw [E.plain k,E.plain ((not_congr (E.agree_slots h early)).mp k)]
  exact ⟨E.agree_high h after k (by omega),rfl,early⟩

end Ledger
end
end GSH.Mixed.Cold
