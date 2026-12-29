module

public import GSH.Service.Announced
public import GSH.Mixed.Geom.SmoothExact
public import GSH.Mixed.Geom.SmoothTimeline

@[expose] public section

/-! The U proposal is settled by its own first visible site.
Neither future letters nor additional null symbols there can
affect the choice of primary or the clearance bit. -/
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
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}
open GSH.Recall
variable {F S}
theorem smooth_seam (F : Almanac T R s C L (Record D M V b Aux)) (past : Smooth R.letter t t' j) (one : Tape.WellFormed L t)
    (two : Tape.WellFormed L t') (atSite : (F.line t).site j) (live : j<(F.line t).bound)
    (early : i+s.δ+299*s.R≤j) :
    F.seam t i=F.seam t' i := by
  have q : F.grid t i=F.grid t' i :=
    Timeline.Smooth.settled_grid (A:=F.actual _ one) (B:=F.actual _ two)
      (P:=F.P) (o:=F.o t) (o':=F.o t') (p:=i) past live rfl rfl atSite early (Nat.le_add_right _ _)
  simp only [seam,Mix.Tiles.top,q]

structure SmoothAnnounced (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    (t u : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop where
  ok : F.uReady S t i
  wf : Tape.WellFormed L u
  past : Smooth R.letter t u (F.uFirst S t i)
  other : F.uFirst S t i<(F.line u).bound

namespace SmoothAnnounced
variable (k : F.SmoothAnnounced S t t' i)
include k

theorem closed : closedAt (L:=L) t i=closedAt (L:=L) t' i := by
  unfold closedAt
  rw [PortRef.smooth_fixed k.past (F.u_strict S k.ok) F.length_pos]

theorem shift : uDisplacement (L:=L) t i=uDisplacement (L:=L) t' i := by
  simp only [uDisplacement,k.closed]

theorem early :
    ((i:Int)+uDisplacement (L:=L) t i).toNat+s.δ+299*s.R≤F.uFirst S t i := by
  have := F.data_possible S k.ok.2.1
  have low := (F.u_bound S k.ok).1
  unfold uSkip extra at low
  split at low <;> omega

theorem same : F.uData S t i=F.uData S t' i := by
  have cut : uTest (L:=L) t i=uTest (L:=L) t' i := by simp only [uTest,k.closed]
  have e := F.smooth_seam k.past k.ok.1 k.wf (F.u_site S k.ok) k.ok.2.2 k.early
  have px := F.data_possible S k.ok.2.1
  have later : (i:Int)+uDisplacement (L:=L) t i≤headAt t' := by
    have r := F.inside k.wf k.other
    have := k.early
    omega
  rw [uData,uData,←cut,←k.shift]
  simp only [ite_eq_left px.1]
  rw [Marked.relative,Marked.relative,ite_eq_left px.2,
    ite_eq_left ⟨px.2.1,later⟩,e]

theorem first : F.uFirst S t i=F.uFirst S t' i := by
  have same : F.uSkip S t i=F.uSkip S t' i := by simp only [uSkip,uBit,k.same,k.shift]
  have v : (F.line t).Exposed (F.line t') (F.uFirst S t i) :=
    Timeline.Smooth.exposed (A:=F.actual _ k.ok.1) (B:=F.actual _ k.wf)
      (P:=F.P) (o:=F.o t) (o':=F.o t') k.past k.ok.2.2 k.other rfl rfl (F.u_site S k.ok)
  rw [uFirst,uFirst,←same]
  exact (v.pick _).eq (Nat.le_refl _)

theorem ready : F.uReady S t' i :=
  ⟨k.wf,by rw [←k.same];exact k.ok.2.1,by rw [←k.first];exact k.other⟩

end SmoothAnnounced
end Almanac
end
end GSH.Mixed.Cold
