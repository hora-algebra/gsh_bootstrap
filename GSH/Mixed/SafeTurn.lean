module

public import GSH.Mixed.Reserve

@[expose] public section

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


open GSH.Pay (Goal)
variable {o : Ticket p M V}

structure Reserves (J : Dispatching F) : Prop where
  low : p.L.k≤J.minV
  high : p.L.k≤(p.L.H+1)/2

theorem fresh_low (k : Reserves J) (u : J.low w i j=some o) :
    safeGeneral p.L.k o.plan.aim.target := by
  obtain ⟨a,c,e,rfl⟩ := Dispatching.low_valid u
  rw [J.low_own e] at u
  split at u
  · contradiction
  split at u
  · simp only [Almanac.askV,billV] at u
    split at u
    · next ok =>
      cases u
      exact safe_low k.low ok.2
    contradiction
  rw [Almanac.askU] at u
  split at u
  · obtain ⟨z,_,m⟩ := Option.bind_eq_some_iff.mp u
    obtain ⟨h,_,e⟩ := Option.bind_eq_some_iff.mp m
    split at e
    · next f => cases e;exact safe_high k.high f
    contradiction
  contradiction

theorem fresh_turn (k : Reserves J) (u : J.all w i j=some o) :
    safeGeneral p.L.k o.plan.aim.target := by
  rw [Dispatching.all] at u
  split at u
  · rw [Almanac.askHigh] at u
    split at u
    · obtain ⟨a,_,x⟩ := Option.bind_eq_some_iff.mp u
      rw [highResult] at x
      split at x
      · next f => cases x;exact safe_high k.high f
      contradiction
    contradiction
  exact fresh_low k u

theorem Arrived.safe (h : Arrived J E S t) (e : S.start.ticket=some o) :
    safeGeneral p.L.k o.plan.aim.target := by
  cases h with
  | start => contradiction
  | paid => exact safe_next e

theorem Arrived.order (h : Arrived J E S t) (k : Reserves J)
    (x : (J.pages E S.past S.start).draw t i j=some o) :
    safeGeneral p.L.k o.plan.aim.target := by
  cases i with
  | zero => exact h.safe (Dispatching.ordered_base.mp x).2
  | succ => exact fresh_turn k (Dispatching.ordered_slot.mp x).2.2.2.2

theorem Arrived.reserved (h : Arrived J E S t) (k : Reserves J)
    (d : S.Granted J E t i j d₀) :
    safeGeneral p.L.k d₀.plan.aim.target := by
  obtain ⟨a,o,x,_,rfl⟩ := d.applied
  exact h.order k x


end Dossier
end
end GSH.Mixed.Cold

