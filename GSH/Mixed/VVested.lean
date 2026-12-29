module

public import GSH.Mixed.VRecallOwner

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

def OnRoute (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) (name : VName p) (f : Residual p M V) :=
  r≤q → name.rank=none ∧ ∃ n, VPath F w r q n ∧ n<name.count.val ∧ Retain f n

namespace VCross
variable (port : VCross J E v l right t₀ k q (via name row f) S₂ y)
include port

theorem vested
    (same : erase v=erase w)
    (way : VPath F w r i m)
    (after : headAt l+Tape.prospect s k t₀<r)
    (fits : OnRoute F w r q name f)
    (owner : (S₂.advance F (y++rest v q) y.length (relay name row f)).start.owner=some f) :
    let S₁ := S₂.advance F (y++rest v q) y.length (relay name row f)
    ∃ r', Brink F w (S₁.script (rest v q)) (headAt l) (headAt right) r r' ∧
      Adequate F S₁ (rest v q) r' := by
  let r' := headAt right+(r-headAt l)
  have eq : r+headAt right=r'+headAt l := by unfold r';omega
  obtain ⟨edge,old⟩ := port.outer same way after eq
  dsimp only
  by_cases lo : r≤q
  · obtain ⟨rank,n,path,b,keep⟩ := fits lo
    have join := via_adequate (path.transfer edge (port.landing eq)) edge.entries.second
      old rank b owner keep
    exact ⟨r',by rw [via_kept rank];exact edge,join⟩
  have deep := port.written (same.symm ▸ way.read) after
  have large := port.position_at
  have known := edge.suffix
  rw [←port.readout] at known
  refine ⟨r',way.outer known deep eq ?_,fun z => by omega⟩
  intro z later
  apply Cold.Pending.clear
  change (S₂.advance F (y++rest v q) y.length (relay name row f)).first<_
  omega

end VCross

end Dossier
end
end GSH.Mixed.Cold

