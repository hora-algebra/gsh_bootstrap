module

public import GSH.Mixed.Geom.RangeSlot

@[expose] public section

/-! After the last discharge in the usable range all later
ordinary targets have to overshoot the cap. In the absence of
discharge, one of two separated visits is mature. -/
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

namespace Dossier


variable {a z h t₀ i' j' y₀ : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {l right : Incidence.Program α M V D₀ b Aux g.d}
    {d₁ : Bid p M V} {fin : F.Final} {hv : Listed V}


namespace Located
variable (loc : Located J E v q S w x)
include loc

theorem overshoots
    (tick : block (F.changed v) q=i+1)
    (no : ¬(terms J E v fin hv).laterPay (i+1) (block (F.changed v) z-1))
    (order : S.Due J E (x++rest v q) i' j' d₀) :
    z<S.position (x++rest v q) j' ∨ d₀.plan.mode=Pay.Mode.terminalV := by
  by_cases terminal : d₀.plan.mode=Pay.Mode.terminalV
  · exact Or.inr terminal
  have cross : Crossing J E v S w (x++rest v q) i' j' d₀ := ⟨loc.phase,order,terminal⟩
  have later : x.length<j' := Nat.le_of_not_gt (loc.waiting.quiet order.1)
  have strict : q<S.position (x++rest v q) j' := by
    rw (occs:=.pos [1]) [←loc.stamp]
    exact point_strict _ (order.1.ordinary terminal).1 later
  have old := strict_block cross.visit strict
  left
  apply Nat.lt_of_not_ge
  intro bad
  have high : block (F.changed v) (S.position (x++rest v q) j')≤block (F.changed v) z :=
    (F.changed v).label_mono bad
  apply no
  refine ⟨_,?_,?_,_,⟨_,_,_,_,_,_,cross,rfl⟩,rfl⟩ <;>
    dsimp only [medal] <;> unfold block at * <;> omega

theorem mature_pair (other : Located J E v r S₁ w' y)
    (tick : block (F.changed v) q=i+1)
    (tock : block (F.changed v) r=j+1)
    (old : 0<i) (wide : i+vGap E<j)
    (no : ¬(terms J E v fin hv).laterPay i j) :
    Matured J E S (x++rest v q) x.length ∨ Matured J E S₁ (y++rest v r) y.length := by
  by_cases start : ∃ i' j' d, S.Due J E (x++rest v q) i' j' d ∧ i'≤x.length
  · obtain ⟨i',j',d,bid,early⟩ := start
    obtain ⟨rfl,eq⟩ := loc.concurrent other tick tock old (by omega) no
    have age := loc.advance_clock other tick tock eq
    have first : E.beat S.past (x++rest v q) (i'-1)≤E.beat S.past (x++rest v q) x.length := by
      rw [beat_read E loc.phase.reached.valid,beat_read E loc.phase.reached.valid]
      exact (F.changed _).label_mono (point_order _ _ (by omega))
    rw [eq] at bid age first
    right
    intro u g d₁ next _
    rw [←(bid.unique next).1]
    omega
  left
  intro i' j' d bid early
  exact (start ⟨i',j',d,bid,early⟩).elim

end Located
end Dossier
end
end GSH.Mixed.Cold
