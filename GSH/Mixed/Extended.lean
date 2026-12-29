module

public import GSH.Mixed.Preserved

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

variable {y' z' : Incidence.Program α M V D₀ b Aux g.d}
    {w' v' : Journal α M (Record D₀ M V b Aux) g.d}
    {N r₁ r₂ : Nat}

theorem horizon (F : Almanac T R s C L (Record D₀ M V b Aux))
    (i q m k : Nat) (past : Inward F t t' i (m+k))
    (short : (F.line t).clock s.δ q≤(F.line t).clock s.δ i + m*s.δ) :
    Inward F t t' q k := by
  obtain ⟨n,a,_,e,l,s₀,s₁,u⟩ := past
  rw [Nat.add_mul] at u
  have e' : (F.line t).clock s.δ q+k*s.δ<(F.line t).clock s.δ n := by omega
  exact ⟨n,a,Nat.lt_of_not_ge (fun bad => by
    have := (F.line t).ordered s.δ bad
    omega),e,l,s₀,s₁,e'⟩


namespace Checkpoint
variable (h : Checkpoint J E v q S w x post action)
include h

theorem extend (fin : F.Final) (hv : Listed V)
    (seg : Segment L t)
    (same : erase v=t ∨ Inward F (erase v) t i (m+preserve E))
    (short : (F.line (erase v)).clock s.δ q≤(F.line (erase v)).clock s.δ i + m*s.δ) :
    ∃ v' w', Entire J E v' ∧ erase v'=t ∧ prior v q=prior v' q ∧
      Checkpoint J E v' q S w' x post action :=
  h.retain fin hv seg (same.imp_right (fun e => horizon F i q m _ e short))

end Checkpoint

end Dossier
end
end GSH.Mixed.Cold

