module

public import GSH.Mixed.WarmEast

@[expose] public section

/-!
A coupled itinerary preserves the entire fresh source, including
the directed rank of a pending U. These statements require only
future coupling. No hypothesis about earlier active visits occurs.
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




namespace Coupled
variable (a : Coupled F r w v)
include a

theorem counts (start : r≤i) (h : F.Counts w i j) : F.Counts v i j := by
  refine ⟨a.valid.mp h.1,(a.attend (Nat.le_trans start h.2.2.1)).mp h.2.1,h.2.2.1,?_⟩
  rintro ⟨k,u,b,l⟩
  exact h.2.2.2 ⟨k,u,b,(a.attend (Nat.le_trans start u)).mpr l⟩

theorem u_time (start : r≤i) (J : Dispatching F) (h : F.uTimely J.S w i j) :
    F.uTimely J.S v i j := by
  have low := Nat.le_trans start (Nat.le_of_lt h.bounds.1)
  refine ⟨?_,(a.near (Nat.le_trans low h.bounds.2) start _).mp h.2.1,?_⟩
  · rw [Almanac.uArrives,←a.text]
    exact ⟨h.1.1,a.counts low h.1.2⟩
  rw [←a.text];exact h.2.2

theorem sources (start : r≤i) (J : Dispatching F) (j : Nat) :
    J.all w i j=J.all v i j := by
  unfold Dispatching.all
  have z := propext (a.attend start)
  have b := propext a.valid

  have d : F.uTimely J.S w i j ↔ F.uTimely J.S v i j :=
    ⟨a.u_time start J,a.symm.u_time start J⟩
  simp only [Dispatching.low,Almanac.askHigh,Almanac.askV,
    Almanac.vArrives,Almanac.askU,d,z,b,a.text]

theorem near_rank (δ n i : Nat) :
    (F.changed w).rank δ n i=(F.changed v).rank δ n i := by
  simp only [Almanac.changed,route_rank,a.text]

theorem names (start : r≤i) {name : Line.Name}
    (h : (F.changed w).Names s.δ i j name) : (F.changed v).Names s.δ i j name := by
  have mn := h.minCost
  have mx := h.maxCost
  have ord := h.ordinal
  have old := h.before
  simp only [a.common.orbit start,a.cost,a.near_rank] at old mn mx ord
  have live := a.site.mp (show Alive (F.changed w) j from ⟨h.alive,h.isSite⟩)
  exact ⟨live.1,live.2,old,mn,mx,ord⟩

theorem left (start : r≤i) (p : Aim) (j : Nat) :
    p.left (F.changed w) i j ↔ p.left (F.changed v) i j := by
  simp only [Aim.left,Line.Fewer,a.common.orbit start,a.common.stop]

theorem moves (start : r≤i) (p : Aim) (j : Nat) :
    p.Moves (F.changed w) s.δ i j ↔ p.Moves (F.changed v) s.δ i j := by
  rw [Aim.Moves,Aim.Moves,a.site,a.left start]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl

  apply and_congr _ Iff.rfl
  have same : (F.changed w).site i=(F.changed v).site i := by
    simp only [Almanac.changed,route,a.text]
  cases p.target with
  | orbit n => rw [Pay.Goal.points,Pay.Goal.points,a.common.stop,same,a.common.orbit start]
  | general n m =>
    rw [Pay.Goal.points,Pay.Goal.points,same]
    exact and_congr Iff.rfl ⟨a.names start,a.symm.names start⟩
  | terminal => rw [Pay.Goal.points,Pay.Goal.points,a.common.stop]

theorem closes (start : r≤i) (p : Aim) :
    p.Closes (F.changed w) i ↔ p.Closes (F.changed v) i := by
  rw [Aim.Closes,Aim.Closes,a.site,a.left start,a.common.stop]

theorem shift_allows (start : r≤q) (late : q≤i) (E : Ledger F)
    (h : Replacement p) (m : Message p) :
    Archive.allows E h w q i m ↔ Archive.allows E h v q i m := by
  have t := Nat.le_trans start late
  have b : block (F.changed w) i-block (F.changed w) q=
      block (F.changed v) i-block (F.changed v) q := by have := a.offset start t;omega
  rw [Archive.allows,Archive.allows,b]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro x
  have u := Nat.le_trans start x
  have d : block (F.changed w) k+E.times.near<block (F.changed w) i ↔
      block (F.changed v) k+E.times.near<block (F.changed v) i := by
    have := a.offset u t;omega

  simp only [Archive.avoid,Archive.looks,a.attend u,a.text,d,a.near t u]

end Coupled
end
end GSH.Mixed.Cold
