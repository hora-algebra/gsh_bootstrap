module

public import GSH.Mixed.VDischarged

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

def requested (f : Residual p M V) : Install p M V :=
  match f with
  | .inl x => .inr x
  | .inr (age,_,price) => .inl ⟨age,true,price⟩

def via (name : VName p) (row : Row p) (f : Residual p M V) : LowPlan p M V :=
  ⟨some name,vHistory (fun _ => none) row,some (requested f)⟩

def relay (name : VName p) (row : Row p) (f : Residual p M V) : Mandate p M V :=
  .low (via name row f) 0 name.goal

theorem height_budget (f : Residual p M V) :
    f.duration≤capacity p := by
  have := p.L.veryLong
  cases f with
  | inl e =>
    have := e.target.count.isLt
    simp only [Residual.duration,HName.goal,capacity]
    cases e.target.rank <;> simp only [Residual.allowance] <;> omega
  | inr z =>
    obtain ⟨a,b,c⟩ := z
    rw [Residual.duration,capacity]
    generalize h₀ : b.plan.goal.adjust p.L a.val=r
    cases r with
    | none => exact Nat.zero_le _
    | some g =>
      generalize b.plan.goal=before at h₀
      cases before <;> simp only [Pay.Goal.adjust] at h₀ <;> split at h₀ <;> cases h₀ <;>
        simp only [Residual.allowance] <;> omega

theorem via_line (name : VName p) (row : Row p) (f : Residual p M V) :
    designated (S.advance F t h (relay name row f)).start.past=some (row,capacity p) := rfl

theorem via_width (name : VName p) (row : Row p) (f : Residual p M V) :
    0<(relay name row f).mode.width p.L ∧
      (name.rank=none → name.count.val≤(relay name row f).mode.width p.L) := by
  have := p.L.window
  have := name.count.isLt
  simp only [relay,VName.goal]
  cases name.rank <;> simp [Mandate.mode,Pay.Mode.width] <;> omega


end Dossier
end
end GSH.Mixed.Cold

