module

public import GSH.Mixed.VGeneral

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

namespace VFlow
variable (flow : VFlow F S x S₁ t i j)
include flow


theorem young
    (immediate : z₀.mode=Pay.Mode.terminalV ∨ z₀.aim.general)
    (lt : z₀.mode≠Pay.Mode.terminalV → S.position (x++t) x.length<S.position (x++t) (x.length+h)) :
    S₁.aperture F t h z₀=Transport.tape (changeAt S x S₁)
      (S.aperture F (x++t) (x.length+h) z₀) := by
  funext m
  simp only [Transport.tape,aperture,Pay.Tape.cut]
  split
  · next size =>
    have ord : z₀.mode≠Pay.Mode.terminalV := by
      intro u;rw [u,Pay.Mode.width] at size;omega
    rw [general_width _ (immediate.resolve_left ord)] at size
    have n₀ := lt ord
    let n := gap t h
    have l : S.position (x++t) (x.length+h)=S.first+headAt x+n := by
      rw [position,point,gap.after,first,Nat.add_assoc]
    have r : S₁.position t h=S₁.first+n := rfl
    have fresh : S₁.first<S₁.position t h := by
      rw [position,Journal.cut] at n₀
      change S.first+headAt x<_ at n₀
      omega
    have early : m<S.span F (x++t) (x.length+h) :=
      Nat.lt_of_lt_of_le size (span_pos flow.rel.ok (Nat.lt_of_le_of_lt (Nat.le_add_right ..) n₀))
    have later : m<S₁.span F t h := Nat.lt_of_lt_of_le size (span_pos flow.rel.valid fresh)
    rw [uncut,uncut,Pay.Tape.advance,Pay.Tape.advance,ite_eq_left later,ite_eq_left early,l,r]
    apply flow.rel.entries.internal
    rw [l] at n₀
    rw [position,Journal.cut] at n₀
    exact Nat.lt_of_lt_of_le size (elapsed_pos n₀)
  rfl

end VFlow


end Dossier
end
end GSH.Mixed.Cold

