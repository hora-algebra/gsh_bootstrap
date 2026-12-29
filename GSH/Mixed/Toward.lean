module

public import GSH.Mixed.Honored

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


namespace OrbitSeat
variable (h : OrbitSeat F S t r age letter price)
include h


theorem plain : (F.changed (S.script t)).Common (F.line (erase (S.script t))) r := by
  refine ⟨rfl,fun _ _ _ => rfl,?_,fun _ _ => rfl,rfl⟩
  intro i l _
  simp [Almanac.changed,Journal.route,h.intact _ l]

theorem actual : (F.changed (S.script t)).chart.step r age.val=S.first := by
  obtain ⟨_,m,e⟩ := Orbit.suffix h.sent h.visits h.inside
  have u : block (F.changed (S.script t)) S.first=
      block (F.changed (S.script t)) r+m :=
    (F.changed _).proceed (Classical.choose_spec h.sent.2) e h.visits.1
  rw [show age.val=m by have := h.length;omega]
  exact e

theorem raw : (F.line (erase (S.script t))).chart.step r age.val=S.first := by
  rw [←h.plain.orbit (Nat.le_refl _)]
  exact h.actual

theorem toward (k : Nat) (lo : k≤age.val) :
    let P := F.line (erase (S.script t))
    let now := F.changed (S.script t)
    let i := P.chart.step r k
    Attend now i ∧ block now i=block now r+k ∧
      P.clock s.δ r+5*(k*s.δ)≤P.clock s.δ i ∧
      P.clock s.δ i+5*((age.val-k)*s.δ)≤P.clock s.δ S.first := by
  let P := F.line (erase (S.script t))
  let i := P.chart.step r k
  have m := F.measured _ h.valid
  have fin : S.first<P.bound := h.visits.1
  have old : i≤S.first := Nat.le_trans (P.chart.order_time lo r) (Nat.le_of_eq h.raw)

  have live : i<P.bound := Nat.lt_of_le_of_lt old fin
  have step : (F.changed (S.script t)).chart.step r k=i := h.plain.orbit (Nat.le_refl _) k
  have atI : Attend (F.changed (S.script t)) i := Orbit.add h.sent ⟨live,k,step⟩
  have arrive : P.chart.step i (age.val-k)=S.first := by
    rw [show i=P.chart.step r k from rfl,←P.chart.step_add,Nat.add_sub_of_le lo]
    exact h.raw
  have last : P.chart.step i (age.val-k)<P.bound := by rw [arrive];exact fin
  have back := m.interval_low (show P.site i from atI.alive.2) last
  rw [arrive] at back
  exact ⟨atI,(F.changed _).proceed (Classical.choose_spec h.sent.2) step live,
    m.interval_low (show P.site r from h.sent.alive.2) live,back⟩


end OrbitSeat

end Dossier
end
end GSH.Mixed.Cold

