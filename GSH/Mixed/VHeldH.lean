module

public import GSH.Mixed.VLowCover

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


/-- For an on-orbit payment the old cache is genuine
through an actual post, and this post is sufficiently old
to support all of the needed inspection at payment. -/
structure Collateral (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d)
    (j r m : Nat) (d : Mandate p M V) : Prop where
  path : VPath F (S.script t) r (S.position t j) m
  ready : Adequate F S t r
  lower : p.L.R≤m
  upper : m≤p.L.d
  cover : d.mode.width p.L≤m+1


namespace Bill
variable (loan : Bill J E S x t key h d₀ slot o e)
include loan

theorem on_orbit (no : ¬RegularEnd o.plan) :
    Attend (F.changed (S.script (x++t))) (S.position (x++t) (x.length+h)) := by
  have end₀ : o.plan.mode≠Pay.Mode.terminalV := fun e => no (.inl e)
  have launch := (loan.moves.ord end₀).2.2
  exact launch.ordinary loan.start (Bool.eq_false_iff.mpr (fun e => no (.inr e)))

theorem heldH (ph : Phase J E v S w (x++t)) (eq : o.plan=.high action (.orbit k)) :
    ∃ r, Collateral F S (x++t) (x.length+h) r action.post.age.val d₀.plan := by
  have seen := loan.on_orbit (by rw [eq];exact fun u => u.elim nofun nofun)
  have exam := loan.won.1.allowed
  have mode : d₀.plan.mode=Pay.Mode.orbitH action.post.age.val := by rw [loan.plan,eq];rfl
  rw [admitted,mode,Pay.Mode.ready] at exam
  obtain ⟨packet,look⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp exam).2
  obtain ⟨lo,hi,use⟩ := Pay.Tape.lookup_pos look
  obtain ⟨r,path,enough⟩ := ph.witness ph.entire seen hi (after_cut use).2
  exact ⟨_,path,enough,lo,Nat.le_of_lt hi,by rw [mode,Pay.Mode.width];omega⟩


end Bill

end Dossier
end
end GSH.Mixed.Cold

