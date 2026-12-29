module

public import GSH.Activity.Exposed

@[expose] public section

/-! Actual pilot judge used by the low qualification procedure.
The fixed lag counts visits, not letters. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)

def AnnouncedAt (h : Nat) (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  AtPort L (F.OpenOK h) w i ∧
    ∃ j, PortRef.Owned L (Journal.erase w) i j ∧ AtPort L (F.EndOK (B:=B) Z h) w j

theorem reports (h : Nat) (k : a.Own c L (Journal.erase w)) :
    F.AnnouncedAt (B:=B) Z h w a.output ↔
    F.OpenOK h w a ∧ F.EndOK (B:=B) Z h w c := by
  unfold AnnouncedAt
  rw [at_known k.start.1 F.outset]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨j,o,r⟩
    rw [k.owned.unique F.opening_size o] at r
    exact (at_known k.end_known F.outset).mp r
  intro r
  exact ⟨_,k.owned,(at_known k.end_known F.outset).mpr r⟩

theorem marked_reports (h : Nat) : Marked (F.AnnouncedAt (B:=B) Z h) := by
  apply ((F.open_marked h).two
    (F.spots.two (F.end_marked (B:=B) Z h).right And).after And).iff
  intro w i _
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨j,_,_,k,r⟩;exact ⟨j,k,r⟩
  rintro ⟨j,k,r⟩
  have t := PortRef.Owned.order k
  rw [Journal.erase_head] at t
  exact ⟨j,t.1,t.2,k,r⟩

theorem send_reports (h : Nat) (e : CommonSite F r w v q)
    (k : a.Own c L (Journal.erase w)) (start : r≤a.output)
    (time : block (F.changed w) a.output+(33+h)≤block (F.changed w) q)
    (yes : F.AnnouncedAt (B:=B) Z h w a.output) : F.AnnouncedAt (B:=B) Z h v a.output := by
  have end0 := k.span F e.first e.pending start
  have y := CommonSite.is_after (w:=w) (F:=F) (i:=a.output) (q:=q) (by omega)
  obtain ⟨t,m⟩ := (F.reports (B:=B) Z h k).mp yes
  exact (F.reports (B:=B) Z h (e.owns k start (by omega))).mpr
    ⟨e.opened t (Nat.le_of_lt y),e.finished m (by omega)⟩

def pilots (h : Nat) : Pilots F where
  eligible := F.AnnouncedAt (B:=B) Z h
  regular := F.marked_reports (B:=B) Z h
  lag := 33+h
  stable := by
    intro r w v q a c e k start time
    refine ⟨F.send_reports (B:=B) Z h e k start time,?_⟩
    have y := CommonSite.is_after (w:=w) (F:=F) (i:=a.output) (q:=q) (by omega)
    have kv := e.owns k start (by omega)
    rw [e.same_block (Nat.le_of_lt y),e.same_block (Nat.le_refl _)] at time
    exact F.send_reports (B:=B) Z h e.symm kv start time

end Almanac
end
end GSH.Mixed.Cold
