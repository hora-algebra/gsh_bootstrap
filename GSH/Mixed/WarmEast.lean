module

public import GSH.Mixed.WarmWest

@[expose] public section

/-!
When the current checkpoint retains the required margin,
the raw slot qualification including all pilot, weak and
stopping clauses is identical on either script.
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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}



variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}

def Calibrated (E : Ledger F) :=
  ∃ (B : GSH.Orbit.Lamp α) (Z : D₀.E.Coarse B.k) (k : Nat),
    k≤E.radius ∧ E.pilot=F.pilots (B:=B) Z k

namespace Warm
variable (h : Warm E q w v)
include h

theorem closes (start : q≤a.output)
    (e : F.EndOK (B:=lamp) Z m w a) : F.EndOK (B:=lamp) Z m v a := by
  have east (u : D₀.E.Raw) :
      F.UsesEast m (a.output+PortRef.endBias a.data:Int) u w a.output →
      F.UsesEast m (a.output+PortRef.endBias a.data:Int) u v a.output :=
    fun f j p => f j ((h.ambient start).mpr p)
  refine ⟨h.valid.mp e.1,?_⟩
  have v₀ := e.2
  cases eq : a.east with
  | some y => rw [eq] at v₀;exact east y v₀
  | none =>
    rw [eq] at v₀
    obtain ⟨l,t,⟨j,p,r,x,y,z⟩,d⟩ := v₀
    refine ⟨l,t,⟨j,(h.later start).mp p,r,x,y,?_⟩,east _ d⟩
    unfold Almanac.Daybreak at z ⊢
    rw [←h.text]
    exact z

theorem low (valid : Calibrated E) (ok : Almanac.permitted L w)
    (visit : q=0 ∨ Attend (F.changed w) q) (start : q≤a.output)
    (slot : a.Own c L (erase w))
    (pass : E.pilot.Qualified E.radius w a.output) :
    E.pilot.Qualified E.radius v a.output := by
  have other := h.valid.mp ok
  have slot' : a.Own c L (erase v) := h.text ▸ slot
  rw [E.pilot.actual E.radius ok slot] at pass
  rw [E.pilot.actual E.radius other slot']
  obtain ⟨e,prev,next,last⟩ := pass
  have span : a.output≤c.output := (slot.owned.order).1
  have after := Nat.le_trans start span
  refine ⟨?_,h.previous start prev,h.following after next,?_⟩
  · obtain ⟨B,Z,k,near,p⟩ := valid
    rw [p] at e ⊢
    obtain ⟨a₀,c₀⟩ := (F.reports (B:=B) Z k slot).mp e
    exact (F.reports (B:=B) Z k slot').mpr
      ⟨h.opens ok visit start near a₀,h.closes after c₀⟩
  obtain ⟨_,same,_⟩ := h.shared
  rw [←same.size]
  have bound := (slot.owned.order).2
  rw [erase_head] at bound
  have := h.offset after (Nat.le_trans after bound)
  omega

theorem qualified (valid : Calibrated E) (ok : Almanac.permitted L w)
    (visit : q=0 ∨ Attend (F.changed w) q) (start : q≤a.output)
    (slot : a.Own c L (erase w)) :

    E.pilot.Qualified E.radius w a.output ↔ E.pilot.Qualified E.radius v a.output :=
  ⟨h.low valid ok visit start slot,
    h.symm.low valid (h.valid.mp ok) (h.begins visit) start
      (a:=a) (c:=c) (h.text ▸ slot)⟩

theorem announce (valid : Calibrated E) (ok : Almanac.permitted L w)
    (visit : q=0 ∨ Attend (F.changed w) q) (start : q≤i) :
    E.announce w i=E.announce v i := by
  by_cases low : (E.announce w i).isSlot
  · obtain ⟨_,_,u⟩ := E.slot.mp low
    obtain ⟨a,c,k,rfl,_⟩ := PortRef.Owned.spots u
    have other : a.Own c L (erase v) := h.text ▸ k
    rw [(E.low_at ok k).1,(E.low_at (h.valid.mp ok) other).1,
      propext (h.qualified valid ok visit start k)]
  have no : ¬(E.announce v i).isSlot := by
    rw [E.slot,←h.text,←h.valid,←E.slot]
    exact low
  by_cases u : Attend (F.changed w) i
  · rw [E.high_at ok u,E.high_at (h.valid.mp ok) ((h.attend start).mp u),h.text]
  rw [E.quiet low u,E.quiet no (mt (h.attend start).mpr u)]

end Warm
end
end GSH.Mixed.Cold
