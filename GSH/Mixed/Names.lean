module

public import GSH.Mixed.Recount
public import GSH.Mixed.CountOnly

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



theorem route_rank {P : Line} (δ z : Nat) : (route P w).rank δ z i=P.rank δ z i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Line.rank_succ,Line.rank_succ,ih,cost]
    rfl

theorem current_name {P : Line} {δ : Nat} {m : Line.Name}
    (b : headAt w≤i) :
    (route P (attach w t)).Names δ i j m ↔ P.Names δ i j m := by
  have e := Journal.continue_on P w t b m.count
  constructor <;> intro h <;>
    obtain ⟨l,r,a,u,v,z⟩ := h <;> refine ⟨l,r,?_,?_,?_,?_⟩ <;>
    simp only [attach,cost,route_rank,e] at * <;> assumption

theorem delay_cost {P : Line} {r₀ δ : Nat}
    (metric : P.Measured δ r₀) (age : i≤j) (early : headAt w≤i)
    (a : Attend (route P (attach w t)) i) (endAt : j<P.bound)
    (near : P.clock δ j ≤ P.clock δ i+2000*δ) :
    block (route P (attach w t)) j≤block (route P (attach w t)) i+400 := by

  let A := route P (attach w t)
  let steps := block A j-block A i
  have sit : P.site i := a.alive.2
  obtain ⟨live,r,o⟩ := a
  have b : A.chart.step i steps≤j := A.age_gap o endAt age
  have e : A.chart.step i steps=P.chart.step i steps := Journal.continue_on P _ _ early _
  rw [e] at b
  have cost := metric.interval_low sit (Nat.lt_of_le_of_lt b endAt)
  have hi := P.ordered δ b
  have m : steps≤400 := Nat.le_of_mul_le_mul_right (c:=δ) (by omega) metric.pos
  change block A j≤block A i+400
  unfold steps at m
  omega
end
end GSH.Mixed.Cold

