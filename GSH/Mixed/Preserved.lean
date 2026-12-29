module

public import GSH.Mixed.Renovated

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

theorem Phase.entire (h : Phase J E v S w t) : Entire J E v := by
  obtain ⟨a,b⟩ := h
  induction a with
  | start k =>
    have x := b.text
    simp only [attach,List.nil_append,returns] at x
    unfold Entire;rw [x];exact ⟨.start k,b⟩
  | paid _ k a ih => exact ih (.step k a b)

def preserve (E : Ledger F) := 100*(backup E+1)


namespace Checkpoint
variable (h : Checkpoint J E v q S w x post action)
include h

theorem retain (fin : F.Final) (hv : Listed V)
    (seg : Segment L t)
    (same : erase v=t ∨ Inward F (erase v) t q (preserve E)) :
    ∃ v' w', Entire J E v' ∧ erase v'=t ∧ prior v q=prior v' q ∧
      Checkpoint J E v' q S w' x post action := by
  rcases same with rfl|⟨n,past,before,left,right,site,_,far⟩
  · exact ⟨v,w,h.phase.entire,rfl,rfl,h⟩
  obtain ⟨v',e,rfl⟩ := Entire.exists J E seg
  rw [preserve,Nat.mul_assoc] at far
  obtain ⟨w',k⟩ := h.renew fin hv e past before ⟨left,site⟩ right far
  exact ⟨_,_,e,rfl,past_cut (past.shorter (Nat.le_of_lt before)),k⟩

end Checkpoint

end Dossier
end
end GSH.Mixed.Cold

