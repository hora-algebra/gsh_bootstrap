module

public import GSH.Mixed.VPrepared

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

theorem Prepared.gives
    (g₀ : Prepared J E S x (rest v q) (headAt l+Tape.prospect s k t₀)
      q name row f key h d₀ slot o e)
    (op : Operating J E) (loc : Located J E v q S w x)
    (far : (F.line (erase v)).clock s.δ (headAt l)+1002*s.δ≤(F.line (erase v)).clock s.δ q) :
    VLink J E v l t₀ k q (via name row f) S x := by
  intro right S₂ y port
  have atQ := g₀.finish
  rw [loc.stamp] at atQ
  have flow := port.flow loc atQ far
  have owner := port.issue loc.phase.word g₀.offer
  have line := via_line (F:=F) (S:=S₂) (t:=y++rest v q) (h:=y.length) name row f
  by_cases quick : RegularEnd o.plan
  · exact g₀.toBill.short op g₀.target quick flow owner (by rw [←g₀.roweq];exact line)
  obtain ⟨r,m,after,hold,access⟩ := g₀.funds quick
  obtain ⟨_,edge,good⟩ := port.vested loc.phase.word hold.path after access owner
  exact g₀.toBill.long op g₀.target (fun gen => quick (.inr gen))
    flow owner (by rw [←g₀.roweq];exact line) hold edge good

end Dossier
end
end GSH.Mixed.Cold

