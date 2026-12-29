module

public import GSH.Mixed.VAccrual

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


theorem attended_age {P : Line} (left : Attend P r) (right : Attend P q) (pos : r≤q)
    (eq : block P r+m=block P q) : AtAge P r q m := by
  rcases Nat.eq_or_lt_of_le pos with rfl|u
  · exact .inl ⟨rfl,by omega⟩
  exact .inr ⟨u,left,by rw [elapsed,ite_eq_left right];omega⟩

namespace VPath
variable (way : VPath F w r q m)
include way

theorem younger (within : k≤m) :
    ∃ i, r≤i ∧ i≤q ∧ Attend (F.changed w) i ∧
      block (F.changed w) i+k=block (F.changed w) q := by
  let P := F.changed w
  let i := P.chart.step r (m-k)
  have hi : i≤q := Nat.le_trans (P.chart.order_time (by omega : m-k≤m) _) (Nat.le_of_eq way.walk)
  have live : i<P.bound := Nat.lt_of_le_of_lt hi way.endpoint.1
  have eq : block P i=block P r+(m-k) :=
    P.proceed (Classical.choose_spec way.source.2) rfl live
  refine ⟨i,P.chart.order_time (Nat.zero_le _) _,hi,Orbit.add way.source ⟨live,m-k,rfl⟩,?_⟩
  have := way.ticks
  unfold P at eq;omega

theorem back (ok : Almanac.permitted L w) (size : k<p.L.d) (within : k≤m)
    (now : Attend (F.changed w) j) (hi : j≤q)
    (over : elapsed (F.changed w) j q≤k) :
    F.newer w q k=F.newer w j (k-elapsed (F.changed w) j q) := by
  obtain ⟨i,_,u,v₀,ticks⟩ := way.younger within
  rw [elapsed,ite_eq_left way.endpoint] at over ⊢
  have lag : block (F.changed w) j≤block (F.changed w) q := Line.label_mono _ hi
  have before : i≤j := Nat.le_of_not_gt (fun bad => by
    have d := AtAge.strict bad v₀ u
    rw [elapsed,ite_eq_left way.endpoint,elapsed,ite_eq_left way.endpoint] at d;omega)
  have a := attended_age v₀ way.endpoint u ticks
  rw [Almanac.newer_visit ok u a size,Almanac.newer_visit ok before
    (attended_age v₀ now before (by omega)) (by omega)]

end VPath

end Dossier
end
end GSH.Mixed.Cold

