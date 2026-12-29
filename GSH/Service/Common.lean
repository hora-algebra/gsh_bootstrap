module

public import GSH.Service.Signs

@[expose] public section

/-! Same prefix through a completed default step, ending at the
first ordered incidence. This includes equality of the symbol
products on the step, without looking past a zero-width suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}
open GSH.Recall
variable {F S}

theorem same_interval {d : Nat} {t u : Tape A M Y d} (past : SamePast t u j) (le : i≤j) :
    between t i j=between u i j := by
  obtain ⟨x,y,z,rfl,rfl,h⟩ := past
  change j≤headAt x at h
  simp only [between,index_first h,index_first (Nat.le_trans le h),
    List.take_append_of_le_length (index_le x j)]

structure Common (F : Almanac T R s C L Y) (S : Station K P)
    (t u : Tape A M Y g.d) (i : Nat) : Prop where
  ok : F.highOK S t i
  wf : Tape.WellFormed L u
  past : SamePast t u ((F.line t).next i)
  other : (F.line t).next i<(F.line u).bound

namespace Common
variable (k : F.Common S t t' i)
include k

theorem entry : (F.line t).site ((F.line t).next i) :=
  (F.line t).next_site k.ok.2.2.2.1

theorem metric : i+5*s.δ≤(F.line t).next i :=
  (F.measured _ k.ok.1).steps_long k.ok.2.1.2 k.ok.2.2.2.1

theorem history : GSH.Sites.PastData (F.chart t) (F.chart t') ((F.line t).next i) :=
  Timeline.site_history (A:=F.actual t k.ok.1) (B:=F.actual t' k.wf)
    (P:=F.P) (o:=F.o t) (o':=F.o t') k.past k.ok.2.2.2.1 k.other rfl rfl

theorem visible : (F.line t).Exposed (F.line t') ((F.line t).next i) :=
  k.history.exposed (F.actual t k.ok.1).ends (F.actual t k.ok.1).signals
    (((F.actual t k.ok.1).site _).mp k.entry)

theorem next : (F.line t).next i=(F.line t').next i :=
  (k.visible.next (i:=i) (Or.inl rfl)).eq (Nat.le_refl _)

theorem scalar : (F.chart t).scalar i=(F.chart t').scalar i := by
  have h := (F.measured _ k.ok.1).front i
  have eq := (k.visible.theta i).eq (Nat.le_trans h (by have := k.metric; omega))
  change (F.chart t).scalar i+s.δ+300*s.R=(F.chart t').scalar i+s.δ+300*s.R at eq
  omega

theorem ok' : F.highOK S t' i := by
  have a : i<(F.line t).next i := (F.line t).next_adv _
  show F.available S t' i ((F.line t').next i)
  rw [←k.next]
  exact ⟨k.wf,⟨Nat.lt_trans a k.other,(k.visible.same i (Nat.le_of_lt a)).symm.trans k.ok.2.1.2⟩,
    k.ok.2.2.1,k.other,k.next.symm⟩

theorem symm : F.Common S t' t i :=
  ⟨k.ok',k.ok.1,by rw [←k.next];exact k.past.symm,by rw [←k.next];exact k.ok.2.2.2.1⟩

theorem interval :
    between t i ((F.line t).next i)=between t' i ((F.line t').next i) := by
  rw [←k.next]
  exact same_interval k.past (Nat.le_of_lt ((F.line t).next_adv _))

theorem compute_eq (h : B.calls t i=B.calls t' i) :
    F.compute S B t i ((F.line t).next i)=F.compute S B t' i ((F.line t').next i) := by
  simp only [compute,Dispatch.Station.inspect,Dispatch.Station.words,zeta,k.interval,k.scalar,h]

theorem data_eq (h : B.calls t i=B.calls t' i) :
    F.highData S B t i=F.highData S B t' i := by
  rw [highData,highData,ite_eq_left k.ok,ite_eq_left k.ok',k.compute_eq B h]

end Common
end Almanac
end
end GSH.Mixed.Cold
