module

public import GSH.Mixed.ShortGoal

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

variable {o : Ticket p M V}



theorem normal_cap (k : packed o.plan)
    (l : Almanac.permitted L (S.script t))
    (b : Attend (F.changed (S.script t)) (S.position t i))
    (c : o.plan.aim.Moves (F.changed (S.script t)) s.δ (S.position t i) (S.position t j)) :
    E.beat S.past t j≤E.beat S.past t i+(30*p.L.H+400) := by
  rw [beat_read E l,beat_read E l]
  have v := c.site.1
  let P := F.changed (S.script t)
  have low := c.2.2.2
  have z := c.2.2.1
  cases f : o.plan with
  | low g age goal =>
    rw [f] at low
    exact Nat.le_trans (limit_low b v (low _ rfl))
      (Nat.add_le_add_left (by have := p.L.veryLong;omega) _)
  | high a g =>
    change block P (S.position t j)≤block P (S.position t i)+(30*p.L.H+400)
    obtain ⟨y,rfl⟩ := k a g f
    rw [f] at z
    change y.goal.points P s.δ (S.position t i) False (S.position t j) at z
    obtain ⟨u,m,e⟩ := b
    have bound := y.count.isLt
    rw [HName.goal] at z
    split at z
    · have e₀ : block P (S.position t j)=block P (S.position t i)+y.count.val :=
        P.proceed e z.2.2 v
      rw [e₀]
      omega

    let a := P.chart.step (S.position t i) y.count.val
    have e₀ : block P a=block P (S.position t i)+y.count.val :=
      P.proceed e rfl z.2.reference_live
    have h : Orbit P (S.position t i) a := ⟨z.2.reference_live,_,rfl⟩
    have ca : Attend P a := Orbit.add ⟨u,_,e⟩ h
    have cost : (F.line (erase (S.script t))).clock s.δ (S.position t j)≤
        (F.line (erase (S.script t))).clock s.δ a+2000*s.δ := by
      rw [←Journal.cost _ (S.script t),←Journal.cost _ (S.script t) _ a]
      exact z.2.maxCost
    have he : block P (S.position t j)≤block P a+400 :=
      delay_cost (t:=t) (F.measured _ l) (Nat.le_of_lt z.2.before)
        (Nat.le_trans (Nat.le_add_right _ _) h.le) ca v cost
    rw [e₀] at he
    exact Nat.le_trans he (by omega)

end Dossier
end
end GSH.Mixed.Cold

