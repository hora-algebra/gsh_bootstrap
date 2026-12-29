module

public import GSH.Mixed.Geom.RoleEast

@[expose] public section

/-! Transfer of the true ordinal at the U counting visit.
The receiving lists may be empty, and an arbitrary claimed
endpoint may fail the membership test on both sides. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

namespace Late
variable (h : Late F t u x y)
include h


theorem visibleSlot (eq : i+y=i'+x) (eq' : j+y=j'+x)
    (low : x+2*s.δ≤i)
    (v : (F.line t).Visible s.δ ((F.line t).pick i) j) :
    (F.line u).Visible s.δ ((F.line u).pick i') j' ∧
    (F.line t).slot s.δ ((F.line t).pick i) j=(F.line u).slot s.δ ((F.line u).pick i') j' := by
  have lo : i≤j := by
    have p : min i (F.line t).bound≤(F.line t).pick i := (search _ _ _).lower
    have := v.live
    have := v.after
    omega
  have R₀ := h.suffix.right (n:=i-x) (by have := F.space.large;omega)
  have r : ReadAt (F.actual t h.old) x (i-x) (j-x) := by
    rw [ReadAt,show x+(i-x)=i by omega,show x+(j-x)=j by omega]
    exact v
  have next := read_on_right (A:=F.actual t h.old) (B:=F.actual u h.new)
    R₀ h.left h.right r
  have ord := rank_on_right (A:=F.actual t h.old) (B:=F.actual u h.new)
    R₀ h.left h.right r
  rw [ReadAt,show y+(i-x)=i' by omega,show y+(j-x)=j' by omega] at next
  rw [RankAt,RankAt,show x+(i-x)=i by omega,show x+(j-x)=j by omega,
    show y+(i-x)=i' by omega,show y+(j-x)=j' by omega] at ord
  exact ⟨next,ord⟩

theorem lineRank (eq : i+y=i'+x) (eq' : j+y=j'+x) (low : x+2*s.δ≤i) :
    Cold.lineRank p (F.line t) s.δ ((F.line t).pick i) j=
    Cold.lineRank p (F.line u) s.δ ((F.line u).pick i') j' := by
  apply option_eq
  intro key
  rw [lineRank_eq,lineRank_eq]
  constructor
  · rintro ⟨v,k⟩
    have o := h.visibleSlot eq eq' low v
    exact ⟨o.1,o.2.symm.trans k⟩
  rintro ⟨v,k⟩
  have o := h.symm.visibleSlot eq.symm eq'.symm (by omega) v
  exact ⟨o.1,o.2.symm.trans k⟩

theorem uRank (S : Station K P) (size : b≤L) (old : a.Known L t) (new : a'.Known L u)
    (e : a.Shift a' x y) (pos : x<a.output) (eq : j+y=j'+x) :
    F.uRank S t a.output j=F.uRank S u a'.output j' := by
  unfold Almanac.uRank requestedRank Almanac.uFirst
  by_cases yes : F.uReady S t a.output
  · rw [ite_eq_left yes,ite_eq_left ((h.uReady S size old new e pos).mp yes)]
    exact h.lineRank (h.uThreshold S size old new e pos) eq
      (by have := h.start old pos;have := old.long;have := F.space.long;omega)
  rw [ite_eq_right yes,ite_eq_right (mt (h.uReady S size old new e pos).mpr yes)]

end Late
end
end GSH.Mixed.Cold
