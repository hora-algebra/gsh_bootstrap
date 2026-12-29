module

public import GSH.Mixed.VVested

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

/-- Data needed at the receiving point for issuing one
outstanding payment. The first alternative is the explicit
H record. The second uses an actual earlier V post. -/
def CanIssue (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (a q : Nat) (name : VName p) (row : Row p) : Residual p M V → Prop
  | .inl h => row=h.row ∧ h.row.isH ∧ h.target.goal.explicitOK p.L
  | .inr (age,letter,_) =>
    ∃ r goal, a<r ∧ VPath F w r q age.val ∧
      name.rank=none ∧ age.val<name.count.val ∧ p.L.R≤age.val ∧
      letter.plan.goal.adjust p.L age.val=some goal ∧
      ∃ place, F.readPost (erase w) r=some (place,letter) ∧
        row=⟨letter.forecast,place.shift (q:Int)⟩

structure Prepared (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d)
    (a q : Nat) (name : VName p) (row : Row p) (f : Residual p M V)
    (key h : Nat) (d : Bid p M V) (slot : Nat) (o : Ticket p M V) (e : Nat) : Prop
    extends Bill J E S x t key h d slot o e where
  roweq : row=inkRow J E S x t key
  target : f.remaining=some (repriced T x slot o e)
  offer : CanIssue F (S.script (x++t)) a q name row f
  funds : ¬RegularEnd o.plan → ∃ r m, a<r ∧
    Collateral F S (x++t) (x.length+h) r m d.plan ∧
    OnRoute F (S.script (x++t)) r q name f

namespace VCross
variable (port : VCross J E v l right t₀ k q (via name row f) S₂ y)
include port

theorem issue
    (same : erase v=erase w)
    (offer : CanIssue F w (headAt l+Tape.prospect s k t₀) q name row f) :
    (S₂.advance F (y++rest v q) y.length (relay name row f)).start.owner=some f := by
  cases f with
  | inl h =>
    obtain ⟨rfl,ok,yes⟩ := offer
    exact via_high _ ok yes
  | inr a =>
    obtain ⟨age,letter,price⟩ := a
    obtain ⟨r,goal,after,path,rank,limit,visible,paid,sign⟩ := offer
    exact port.honored same path after rank limit visible paid sign
end VCross

end Dossier
end
end GSH.Mixed.Cold

