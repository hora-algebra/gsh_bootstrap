module

public import GSH.Mixed.VPosted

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}

theorem later_source {P Q : Line} {x n z d α : Nat}
    (common : P.Common Q r) (active : P.chart.step r n=x) (small : n≤d)
    (far : Q.chart.step α d<z)
    (short : P.Fewer x (d-n) z) (edge : z≤P.bound) :
    α<r := by
  have bound := (P.fewer_iff edge).mp short
  have past : z≤P.chart.step r d := by
    rw [←Nat.add_sub_of_le small,Chart.step_add,active]
    exact bound
  rw [common.orbit (Nat.le_refl _)] at past
  exact Nat.lt_of_not_ge (fun bad =>
    Nat.not_lt_of_ge (Nat.le_trans past (Q.chart.order_start bad d)) far)

theorem OrbitSeat.after
    (e : OrbitSeat F S t r age letter price)
    (due : S.Due J E t 0 j d₀)
    (threshold : (F.line (erase (S.script t))).chart.step a₀ p.L.d<
      (F.line (erase (S.script t))).bound)
    (late : (F.line (erase (S.script t))).chart.step a₀ p.L.d<S.position t j ∨
      d₀.plan.mode=Pay.Mode.terminalV) : a₀<r := by
  obtain ⟨i,o,y,move,rfl⟩ := due.1.applied
  obtain ⟨rfl,announce⟩ := Dispatching.ordered_base.mp y
  rw [Start.ticket,e.hold] at announce
  obtain ⟨target,_,rfl⟩ := Option.map_eq_some_iff.mp announce
  have app := e.visits.alive
  have threshold' : (F.line (erase (S.script t))).chart.step a₀ p.L.d<
      (F.changed (S.script t)).bound := threshold
  have first : point S.past t 0=S.first := by rfl
  rcases move.2.2.2 with ordinary|last
  · have z := ordinary.2.2
    have cap := z.2.2.2 _ rfl
    rw [first] at cap
    have strict := late.resolve_right fun term => z.open ((Mandate.terminal move.2.1).mp term)
    exact later_source e.plain e.actual (Nat.le_of_lt age.isLt) strict cap (Nat.le_of_lt z.site.1)
  have cap := last.2.2.2 (first.symm ▸ app) _ rfl
  rw [first] at cap
  exact later_source e.plain e.actual (Nat.le_of_lt age.isLt) threshold' cap (Nat.le_refl _)


end Dossier
end
end GSH.Mixed.Cold

