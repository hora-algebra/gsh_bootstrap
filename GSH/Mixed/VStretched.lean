module

public import GSH.Mixed.VHeldV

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


theorem stretch (piece : VPiece F S (x++t) (S.position (x++t) slot) (S.first+headAt x)
      r m e (.orbit k) letter (inkRow J E S x t key))
    (eq : o.plan=.low letter.plan m (.orbit k)) :
    Collateral F S (x++t) (x.length+h) r (m+k) d₀.plan := by
  let P := F.line (erase (S.script (x++t)))
  have ord : o.plan.mode≠Pay.Mode.terminalV := by rw [eq];exact nofun
  have live := loan.on_orbit (by rw [eq];exact fun u => u.elim nofun nofun)
  have moving : o.plan.aim.Moves P s.δ (S.position (x++t) slot)
      (S.position (x++t) (x.length+h)) :=
    (current_moves (t:=x++t) (bounds _ _ _).1).mp (loan.moves.ord ord).2.2
  have paid := moving.2.2.1
  rw [eq] at paid
  have reach : P.chart.step (S.position (x++t) slot) k=S.position (x++t) (x.length+h) :=
    paid.2.2
  have goal : o.plan.mode=Pay.Mode.orbitV (m+k) := by rw [eq];rfl
  have lo : e<k := (loan.span.prev reach (loan.after (loan.plan.symm ▸ ord)).1).1
  have before : P.Fewer (S.position (x++t) slot) (p.L.d-m) (S.position (x++t) (x.length+h)) :=
    moving.2.2.2 _ (by rw [eq];rfl)
  have upper : k≤p.L.d-m := by
    apply Nat.le_of_not_gt
    intro bad
    have g := (P.fewer_iff (Nat.le_of_lt moving.site.1)).mp before
    have f := P.chart.strict_time bad (S.position (x++t) slot)
    rw [reach] at f
    exact Nat.not_le_of_gt f g
  have := piece.earlier
  have := piece.available
  refine ⟨⟨piece.fromPost.read,piece.fromPost.pending,live,?_⟩,piece.ready,by omega,by omega,?_⟩
  · rw [Chart.step_add,piece.fromPost.step];exact reach
  rw [loan.plan,goal,Pay.Mode.width]
  omega


end Bill

end Dossier
end
end GSH.Mixed.Cold

