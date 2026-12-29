module

public import GSH.Mixed.VAtPost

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

theorem outer (late : Late F (erase w) (erase v) i j)
    (deep : i+2*s.δ<r) (eq : r+j=r'+i) (clean : Cold.Pending v r') :
    Brink F w v i j r r' := by
  have shift : (r':Int)-r=(j:Int)-i := by omega
  refine ⟨late,eq,Nat.le_of_lt deep,fun k => ?_,way.source,?_,?_⟩
  · rw [shift];exact late.readPost (by omega) (by omega)
  · obtain ⟨z,h⟩ := way.read
    exact occupied (late.postCopy eq deep h)
  intro k l
  exact iff_of_false (way.pending _ (by omega)) (clean _ (by omega))

end VPath

namespace VCross
variable (port : VCross J E v l right t₀ k q (via name row f) S₂ y)
include port

theorem written (seen : ∃ z, F.readPost (erase v) r=some z)
    (after : headAt l+Tape.prospect s k t₀<r) : headAt l+2*s.δ<r := by
  obtain ⟨z,ok⟩ := seen
  rw [port.text] at ok
  exact port.deep after (Almanac.post_valid ok).2.2.1

theorem outer
    (same : erase v=erase w)
    (way : VPath F w r i m)
    (after : headAt l+Tape.prospect s k t₀<r)
    (eq : r+headAt right=r'+headAt l) :
    Brink F w (S₂.script (y++rest v q)) (headAt l) (headAt right) r r' ∧ S₂.first<r' := by
  have deep := port.written (same.symm ▸ way.read) after
  have old := port.before
  have late := port.late
  rw [same] at late
  refine ⟨way.outer late deep eq ?_,by omega⟩
  intro z y
  apply Cold.Pending.clear
  change S₂.first<_
  omega

theorem stamp :
    EqAt U ((headAt right:Int)-headAt l) (q:Int) (S₂.place (y++rest v q) y.length) := by
  rw [EqAt,Dossier.place,Dossier.position,Journal.cut]
  conv => rhs; rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  congr 1
  have := port.position
  unfold first at *
  omega

end VCross

end Dossier
end
end GSH.Mixed.Cold

