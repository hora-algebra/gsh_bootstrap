module

public import GSH.Mixed.VInstant

@[expose] public section

/-! An ordinary interval starting at a remembered post. The post
and every younger entry can be read from the unmodified route
inside this interval. -/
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


structure VPath (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q m : Nat) : Prop where
  read : ∃ z, F.readPost (erase w) r=some z
  pending : Cold.Pending w r
  endpoint : Attend (F.changed w) q
  step : (F.line (erase w)).chart.step r m=q

namespace VPath
variable (way : VPath F w r q m)
include way

theorem source : Attend (F.changed w) r := way.read.elim fun _ p₀ => occupied p₀

theorem early : r≤q := by
  rw [←way.step]
  exact Chart.order_time _ (Nat.zero_le _) r

theorem walk : (F.changed w).chart.step r m=q :=
  ((way.pending.after _).orbit (Nat.le_refl _) _).trans way.step

theorem ticks : block (F.changed w) r+m=block (F.changed w) q :=
  ((F.changed w).proceed (Classical.choose_spec way.source.2) way.walk way.endpoint.1).symm

theorem time : elapsed (F.changed w) r q=m := by
  have := way.ticks
  rw [elapsed,ite_eq_left way.endpoint];omega

theorem on : AtAge (F.changed w) r q m := by
  rcases Nat.eq_or_lt_of_le way.early with rfl|a
  · exact .inl ⟨rfl,by have := way.ticks;omega⟩
  exact .inr ⟨a,way.source,way.time⟩

end VPath

def Adequate (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (r : Nat) :=
  r≤S.first → Attend (F.changed (S.script t)) S.first ∧
    ∀ m, m<p.L.d → m≤elapsed (F.changed (S.script t)) r S.first →
      S.table m=F.newer (S.script t) S.first m


end Dossier
end
end GSH.Mixed.Cold

