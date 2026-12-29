module

public import GSH.Mixed.VAward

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


/-- What remains of the original site nominations at a carried
order and a specified target. The power used in the price starts
at the first counting gap of the issue. -/
structure Saved (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d)
    (key h : Nat) (d : Bid p M V) : Prop where
  won : S.Due J E (x++t) key (x.length+h) d
  old : retired E S x t key
  cut : Canonical x
  quiet : seals x=0
  arrived : Arrived J E S (x++t)

def inkRow (J : Dispatching F) (E : Ledger F)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x t : Incidence.Program α M V D₀ b Aux g.d) (k : Nat) :=
  vMark ((S.sample J E (x++t)).notice k).row (S.first+headAt x)

namespace VFlow
variable (flow : VFlow F S x S₁ t i j)
include flow


theorem issue (ok : Equipped J E) (old : Saved J E S x t key h d₀)
    (named : S₁.start.owner=some f)
    (signed : designated S₁.start.past=some (inkRow J E S x t key,capacity p))
    (paid : J.applyFor E S₁.past S₁.start t 0 h d₁)
    (mode : d₀.plan.mode=d₁.plan.mode)
    (gen : d₀.plan.aim.general=d₁.plan.aim.general)
    (ready : S₁.admitted F t h d₁.plan) :
    S₁.Due J E t 0 h d₁ := by
  have src : (S₁.sample J E t).notice 0=Message.notice
      (Message.old (some (Beacon.Past.stored
        ((inkRow J E S x t key).shift (-(S₁.first:Int))),capacity p))) 0 := by
    change Message.notice (Queue.startMessage S₁.start S₁.first) _=_
    rw [Queue.startMessage,Start.held,named,signed]
    rfl
  have hear : ((S₁.sample J E t).notice 0).present := by rw [src];trivial
  refine Granted.forced ⟨paid,hear,flow.relay ok old.won.1 old.old paid mode gen hear ?_ ?_,
    .inr (.inl rfl),ready⟩ Pending.initial
  · rw [src];rfl
  rw [src];exact vMark.stored .. 

end VFlow


end Dossier
end
end GSH.Mixed.Cold

