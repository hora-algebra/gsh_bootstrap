module

public import GSH.Mixed.VSenderH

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

theorem VSlot.prepare
    (old : VSlot J E v q S w x (headAt l+Tape.prospect s k t₀))
    (setup : VSetup J E read m) (text : erase v=l++t₀)
    (active : (F.line (l++t₀)).chart.step (headAt l+Tape.prospect s k t₀) p.L.d<F.stop (l++t₀))
    (busy : Busy J E S (x++rest v q) x.length) :
    ∃ key h d₀ slot o e, Supply J E S x (rest v q) l t₀ k q m key h d₀ slot o e := by
  obtain ⟨i,h,d,slot,o,e,loan⟩ := old.borrow setup.op busy
  have phrase := old.phase.word.symm.trans text
  have stamp : S.first+headAt x=q := by simpa only [position,cut,first] using old.stamp
  have limit := (old.due loan.won loan.before).1
  rw [vCap,old.phase.word] at limit
  refine ⟨i,h,d,slot,o,e,?_⟩
  cases eq : o.plan with
  | high => exact loan.senderH setup old.phase phrase stamp (old.range text rfl) limit eq
  | low =>
    apply loan.senderV setup old.phase phrase stamp (old.range text rfl) _ limit eq
    rw [vCap]
    exact show _<F.stop _ from by rw [phrase];exact active


end Dossier
end
end GSH.Mixed.Cold

