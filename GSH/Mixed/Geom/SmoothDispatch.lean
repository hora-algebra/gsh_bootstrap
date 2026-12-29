module

public import GSH.Mixed.Geom.SmoothCount

@[expose] public section

/-! Every ticket requested before a common high cut, possibly
at the cut itself, is transferable once its slot is settled. -/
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

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}


variable {minV : Nat} {o : Ticket p M V} {rec₀ : RightPacket p M V}
    {J : Dispatching F} {B : Board K H (Record D₀ M V b Aux) g.d}

namespace Almanac
theorem smooth_u (laws : Laws T) (ready : West.Ready S s step) (h : SmoothSite F r w v q)
    (u : a.Known L (erase w)) (le : j≤q) (x : F.askU S reg step w a.output j=some o) :
    F.askU S reg step v a.output j=some o := by
  have e := u_valid x
  have k := e.smooth_shared h le
  have early := Nat.lt_of_lt_of_le e.bounds.1 (Nat.le_trans e.bounds.2 le)
  have eq := h.same.prod_eq laws
    (Nat.le_trans (Nat.le_of_lt e.bounds.1) e.bounds.2) le
  rw [askU,ite_eq_left e,h.debit (reg:=reg) ready u early,eq,k.same,e.smooth_rank h le] at x
  rw [askU,ite_eq_left (e.smooth_transfer h le)]
  exact x

theorem smooth_v (laws : Laws T) (ready : West.Ready S s step) (h : SmoothSite F r w v q)
    (u : a.Own c L (erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q)
    (lo : a.output≤j) (le : j≤q)
    (x : F.askV S reg step minV w a.output j rec₀=some o) :
    F.askV S reg step minV v a.output j rec₀=some o := by
  have early := Nat.lt_of_le_of_lt u.order (h.resolved u after old)
  rw [askV,h.debit (reg:=reg) ready u.start.1 early,
    h.same.prod_eq laws lo le,propext (h.same_arrival (j:=j) u after old)] at x
  exact x

theorem smooth_h (prompt : F.SmoothPrompt S B) (h : SmoothSite F r w v q)
    (after : r≤i) (att : Attend (F.changed w) i)
    (before : block (F.changed w) i<block (F.changed w) q)
    (hi : j≤q) {a : Rank p} (seen : F.hRank S B (erase w) i j=some a) :
    F.hRank S B (erase v) i j=some a := by
  obtain ⟨ok,l,e⟩ := rank_valid.mp seen
  have k := h.completed after att before ok.1.2.2.1
  have xx := (k.seen prompt).eq ok.2
  have lim := Nat.le_trans l.after hi
  apply rank_valid.mpr
  refine ⟨(k.ok_iff prompt).mp ok,?_,?_⟩
  · rw [←xx]
    exact (h.raw.visible h.here.2 hi).mp l
  rw [←xx,←h.raw.slot h.here.2 lim hi]
  exact e


end Almanac

namespace Dispatching
theorem smooth_low (laws : Laws T) (h : SmoothSite F r w v q) (after : r≤i)
    (old : block (F.changed w) i+22≤block (F.changed w) q)
    (lo : i≤j) (le : j≤q) (x : J.low w i j=some o) :
    J.low v i j=some o := by
  obtain ⟨a,c,u,rfl⟩ := low_valid x
  rw [J.low_own u] at x
  rw [J.low_own (h.owns u after old)]
  split at x
  · contradiction
  next no =>
    rw [ite_eq_right no]
    split at x
    · next yes =>
      rw [ite_eq_left yes]
      exact Almanac.smooth_v laws J.ready h u after old lo le x
    next bad =>
      rw [ite_eq_right bad]
      exact Almanac.smooth_u laws J.ready h u.start.1 le x


end Dispatching

namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

theorem high (prompt : F.SmoothPrompt J.S J.B)
    (after : r≤i) (before : block (F.changed w) i<block (F.changed w) q)
    (lo : i≤k) (le : k≤q) (yes : F.askHigh J.S J.B w i k=some o) :
    F.askHigh J.S J.B v i k=some o := by
  obtain ⟨a,e,g,seen,x⟩ := Almanac.h_valid.mp yes
  apply Almanac.h_valid.mpr
  refine ⟨(h.same_visit (Nat.le_trans lo le)).mp a,(h.follows after a before).symm.trans e,
    g,Almanac.smooth_h prompt h after a before le seen,?_⟩
  rwa [←(h.issued prompt after a before).1]

theorem through (laws : Laws T) (prompt : F.SmoothPrompt J.S J.B)
    (after : r≤i) (old : block (F.changed w) i+22≤block (F.changed w) q)
    (lo : i≤k) (le : k≤q) (yes : J.all w i k=some o) : J.all v i k=some o := by
  simp only [Dispatching.all,←h.same_visit (Nat.le_trans lo le),h.first,h.second,true_and] at yes ⊢
  split at yes
  next a => rw [ite_eq_left a];exact h.high (J:=J) prompt after (by omega) lo le yes
  next a => rw [ite_eq_right a];exact Dispatching.smooth_low laws h after old lo le yes

theorem candidate (laws : Laws T) (prompt : F.SmoothPrompt J.S J.B)
    (after : r≤i) (old : block (F.changed w) i+22≤block (F.changed w) q)
    (lo : i≤k) (le : k<q) (yes : J.all w i k=some o) : J.all v i k=some o :=
  h.through laws prompt after old lo (Nat.le_of_lt le) yes


end SmoothSite
end
end GSH.Mixed.Cold

