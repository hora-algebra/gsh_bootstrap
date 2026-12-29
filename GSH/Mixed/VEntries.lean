module

public import GSH.Mixed.VVisits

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


theorem transfer (edge : Brink F w v i j r r') (pos : q+r'=q'+r) :
    VPath F v r' q' m := by
  have ok := way.early
  have next := edge.paths.move ok pos way.endpoint
  have time := edge.time pos ok
  have clean : Cold.Pending v r' := by
    intro l old
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt old)
    exact fun bad => way.pending _ (by omega) ((edge.agree a (by omega)).mpr bad)
  obtain ⟨p₀,read⟩ := way.read
  have z := edge.read 0
  rw [Nat.add_zero,Nat.add_zero,read] at z
  refine ⟨⟨_,z⟩,clean,next,?_⟩
  obtain ⟨_,k,b⟩ := Orbit.suffix edge.other next (by omega)
  have step : block (F.changed v) q'=block (F.changed v) r'+k := (F.changed v).proceed (Classical.choose_spec edge.other.2) b next.1
  rw [←(clean.after _).orbit (Nat.le_refl _),show m=k by have := way.ticks;omega]
  exact b

theorem newer (edge : Brink F w v i j r r') (pos : q+r'=q'+r)
    (size : k<p.L.d) (lo : k≤m) :
    F.newer v q' k=(F.newer w q k).map (Transport.item ((r':Int)-r)) := by
  obtain ⟨a,f,g,z,u⟩ := way.younger lo
  have age := attended_age z way.endpoint g u
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le f
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le way.early
  rw [show q'=r'+x by omega]
  exact edge.entries.paid age (by omega) size
end VPath

end Dossier
end
end GSH.Mixed.Cold

