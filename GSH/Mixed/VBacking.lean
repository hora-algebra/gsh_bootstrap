module

public import GSH.Mixed.VEntries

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

namespace Collateral
variable (hold : Collateral F S (x++t) (x.length+h) r m z₀)
include hold

omit hold in
theorem project (flow : VFlow F S x S₁ t i j)
    (edge : Brink F (S.script (x++t)) (S₁.script t) i j r r') :
    S.position (x++t) (x.length+h)+r'=S₁.position t h+r := by
  have := edge.aligned
  have := flow.rel.aligned
  have := VFlow.pos (S:=S) (S₁:=S₁) (t:=t) (x:=x) h
  omega

theorem counted (flow : VFlow F S x S₁ t i j)
    (edge : Brink F (S.script (x++t)) (S₁.script t) i j r r')
    (good : Adequate F S₁ t r') :
    S₁.aperture F t h z₀=Transport.tape (changeAt S x S₁)
      (S.aperture F (x++t) (x.length+h) z₀) := by
  have pos := project (h:=h) flow edge
  have shift : changeAt S x S₁=(r':Int)-r := by
    rw [changeAt]
    have := edge.aligned
    have := flow.rel.aligned
    omega
  funext k
  simp only [aperture,Transport.tape,Pay.Tape.cut,shift]
  split
  · next low =>
    have size : k<p.L.d := Nat.lt_of_lt_of_le low (mode_bound ..)
    have within : k≤m := by have := hold.cover;omega
    rw [hold.ready.access hold.path edge.entries.first size within,
      good.access (hold.path.transfer edge pos) edge.entries.second size within]
    exact hold.path.newer edge pos size within
  rfl

end Collateral

end Dossier
end
end GSH.Mixed.Cold

