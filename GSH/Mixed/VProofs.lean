module

public import GSH.Mixed.VSupport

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


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem before : key≤x.length := by
  rcases loan.old with rfl|late
  · exact Nat.zero_le _
  apply Nat.le_of_not_gt
  intro bad
  have := E.steady S.past (x++t) (show x.length≤key-1 by omega)
  omega

theorem preamble : Attend (F.changed (S.script (x++t))) (S.first+headAt x) := by
  have u := loan.finish
  rw [position,cut] at u
  exact u

theorem activeV
    (eq : o.plan=.low π m goal)
    (piece : VPiece F S (x++t) (S.position (x++t) slot) (S.first+headAt x)
        r m e goal letter (inkRow J E S x t key))
    (threshold : vCap F (S.script (x++t)) a₀<(F.changed (S.script (x++t))).bound)
    (late : vCap F (S.script (x++t)) a₀<S.position (x++t) (x.length+h) ∨
      d₀.plan.mode=Pay.Mode.terminalV) : a₀<r := by
  have enough : m≤p.L.d := by have := piece.available;omega
  have old := piece.fromPost
  rcases loan.moves.2.2.2 with now|now
  · have a := now.2.2
    have far := late.resolve_right (fun term => a.open ((Mandate.terminal loan.moves.2.1).mp
      (loan.plan ▸ term)))
    exact later_source (old.pending.after _) old.walk enough far
      (a.2.2.2 _ (by rw [eq];rfl)) (Nat.le_of_lt a.site.1)
  have cap := now.2.2.2 loan.start.alive _ (by rw [eq];rfl)
  exact later_source (old.pending.after _) old.walk enough threshold cap (Nat.le_refl _)

end Bill

end Dossier
end
end GSH.Mixed.Cold

