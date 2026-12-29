module

public import GSH.Mixed.VPathSeek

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


theorem Adequate.access (enough : Adequate F S t r)
    (way : VPath F (S.script t) r (S.position t j) m)
    (ok : Almanac.permitted L (S.script t))
    (size : k<p.L.d) (within : k≤m) :
    S.uncut F t j k=F.newer (S.script t) (S.position t j) k := by
  let P := F.changed (S.script t)
  let z := S.position t j
  have hi : S.first≤z := (bounds _ _ _).1
  rw [uncut,Pay.Tape.advance,span,capElapsed,ite_eq_left ok]
  split
  · rfl
  next late =>
    have over : elapsed P S.first z≤k := by unfold P z;omega
    have le : r≤S.first := Nat.le_of_not_gt (fun bad => by
      have small := AtAge.strict bad way.source way.early
      rw [way.time] at small
      unfold P z at over;omega)
    obtain ⟨att,hold⟩ := enough le
    rw [way.back ok size within att hi over,show min p.L.d (elapsed P S.first z)=
      elapsed P S.first z by omega]
    apply hold _ (by omega)
    unfold P z at over
    have x : block (F.changed (S.script t)) S.first≤
      block (F.changed (S.script t)) (S.position t j) := Line.label_mono _ hi
    have := way.ticks
    simp only [elapsed,P,z,ite_eq_left att,ite_eq_left way.endpoint];omega

end Dossier
end
end GSH.Mixed.Cold

