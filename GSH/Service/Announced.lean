module

public import GSH.Service.Closed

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

structure Announced (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    (t u : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop where
  ok : F.uReady S t i
  wf : Tape.WellFormed L u
  past : SamePast t u (F.uFirst S t i)
  other : F.uFirst S t i<(F.line u).bound

namespace Announced
variable (k : F.Announced S t t' i)
include k

theorem closed : closedAt (L:=L) t i=closedAt (L:=L) t' i := by
  unfold closedAt
  rw [PortRef.fixed k.past (F.u_strict S k.ok) F.length_pos]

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
  have e := F.seam_same k.past k.ok.1 k.wf (F.u_site S k.ok) k.ok.2.2 k.early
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
    Timeline.exposed (A:=F.actual _ k.ok.1) (B:=F.actual _ k.wf)
      (P:=F.P) (o:=F.o t) (o':=F.o t') k.past k.ok.2.2 k.other rfl rfl (F.u_site S k.ok)
  rw [uFirst,uFirst,←same]
  exact (v.pick _).eq (Nat.le_refl _)

theorem ready : F.uReady S t' i :=
  ⟨k.wf,by rw [←k.same];exact k.ok.2.1,by rw [←k.first];exact k.other⟩

end Announced
end Almanac
end
end GSH.Mixed.Cold
