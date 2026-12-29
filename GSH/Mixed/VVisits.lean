module

public import GSH.Mixed.VStretched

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
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

namespace VPath
variable (way : VPath F w r q m)
include way

theorem toward (valid : Almanac.permitted L w) (k : Nat) (lo : k≤m) :
    let P := F.line (erase w)
    let now := F.changed w
    let i := P.chart.step r k
    Attend now i ∧ block now i=block now r+k ∧
      P.clock s.δ r+5*(k*s.δ)≤P.clock s.δ i ∧
      P.clock s.δ i+5*((m-k)*s.δ)≤P.clock s.δ q := by
  let P := F.line (erase w)
  let i := P.chart.step r k
  have met := F.measured _ valid
  have fin : q<P.bound := way.endpoint.1
  have old : i≤q := Nat.le_trans (P.chart.order_time lo r) (Nat.le_of_eq way.step)

  have live : i<P.bound := Nat.lt_of_le_of_lt old fin
  have step : (F.changed w).chart.step r k=i := (way.pending.after _).orbit (Nat.le_refl _) k
  have atI : Attend (F.changed w) i := Orbit.add way.source ⟨live,k,step⟩
  have arrive : P.chart.step i (m-k)=q := by
    rw [show i=P.chart.step r k from rfl,←P.chart.step_add,Nat.add_sub_of_le lo]
    exact way.step
  have last : P.chart.step i (m-k)<P.bound := by rw [arrive];exact fin
  have back := met.interval_low (show P.site i from atI.alive.2) last
  rw [arrive] at back
  exact ⟨atI,(F.changed _).proceed (Classical.choose_spec way.source.2) step live,
    met.interval_low (show P.site r from way.source.alive.2) live,back⟩


theorem warm
    (e : Brink F w v i j r r') (atQ : q+r'=q'+r)
    (size : E.radius+250≤m) :
    ∃ k k', Rear E w v i j k k' q q' := by
  let P := F.line (erase w)
  let i := P.chart.step r 220
  obtain ⟨att,num,big,warm⟩ := way.toward e.suffix.old 220 (by omega)
  have start : r≤i := P.chart.order_time (Nat.zero_le _) r

  let i' := r'+(i-r)
  have eq : i+r'=i'+r := by unfold i';omega
  have part := e.parted att start eq (by omega)
  refine ⟨i,i',part,by omega,?_,?_,?_,way.endpoint⟩
  · exact Nat.le_trans (P.chart.order_time (by omega : 220≤m) r)
      (Nat.le_of_eq way.step)
  · have : block (F.changed w) i=block (F.changed w) r+220 := num
    have := way.ticks
    omega
  simp only [Almanac.changed,Journal.cost]
  have : 21*s.δ≤(m-220)*s.δ := Nat.mul_le_mul_right _ (by omega)
  change P.clock _ i+_ ≤ P.clock _ _
  change P.clock _ i+_ ≤ P.clock _ _ at warm
  omega



end VPath

end Dossier
end
end GSH.Mixed.Cold

