module

public import GSH.Mixed.Outlook

@[expose] public section

/-!
Transporting an actual request, not a vote about an owner.
Products begin at the common counting point and include the
same ordered zero steps in either prefix.
-/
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


def Eligible (S : RegisterState α M V D₀ b Aux g.d) (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) (b : Bid p M V) :=
  J.applyFor E S.past S.start t (i+1) j b ∧ (S.sample J E t).Before E.times U (i+1)

theorem eligible :
    S.Eligible J E t i j d₀ ↔
    FirstGap t i ∧ Archive.accepted J E S t i ∧
      ∃ a o, i≤a ∧ J.all (S.script t) (S.position t i) (S.position t a)=some o ∧
        F.Travel S.past t a j o ∧ Almanac.payoff (T:=T) t a j o=d₀ := by
  constructor
  · rintro ⟨⟨a,o,r,p,rfl⟩,b⟩
    obtain ⟨ok,i₀,_,l,x⟩ := Dispatching.ordered_slot.mp r
    exact ⟨i₀,⟨ok,b⟩,a,o,l,x,p,rfl⟩
  rintro ⟨i₀,⟨ok,b⟩,a,o,l,x,p,rfl⟩
  exact ⟨⟨a,o,Dispatching.ordered_slot.mpr ⟨ok,i₀,p.2.2.1,l,x⟩,p,rfl⟩,b⟩


namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem offer (J : Dispatching F) (i k : Nat) :
    J.all (S.script (x++t)) (S.position (x++t) (x.length+i))
      (S.position (x++t) (x.length+k))=
      J.all (S₁.script t) (S₁.position t i) (S₁.position t k) := by
  rw [h.pos,h.pos]
  exact h.pair.sources (bounds S₁.past t i).1 J _

theorem transfers :
    S.Eligible J E (x++t) (x.length+i) (x.length+j) d₀ ↔ S₁.Eligible J E t i j d₀ := by
  rw [eligible,eligible,h.canonical]
  constructor
  · rintro ⟨f,u,z,p,l,a,v,rfl⟩
    have e : x.length≤z := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [h.offer] at a
    rw [Almanac.payoff,Passage.ordered]
    exact ⟨f,(h.compare _ f).mp u,k,p,by omega,a,(h.travel ..).mp v,rfl⟩
  rintro ⟨f,u,z,p,l,a,v,rfl⟩
  refine ⟨f,(h.compare _ f).mpr u,x.length+z,p,by omega,?_,(h.travel ..).mpr v,?_⟩
  · rw [h.offer];exact a
  rw [Almanac.payoff,Passage.ordered]
  rfl

theorem sameGoal (a : S₁.Eligible J E t i j d₀) :
    (S.sample J E (x++t)).SameGoal (S₁.sample J E t) x.length (i+1) := by
  have b := (h.transfers.mpr a).1

  constructor <;> rw [←Nat.add_assoc, sample, sample, Dispatching.charge b,
    Dispatching.charge a.1] <;> rfl

theorem checks (a : S₁.Eligible J E t i j d₀) :
    (S.sample J E (x++t)).Rest E.times U (x.length+(i+1)) ↔
    (S₁.sample J E t).Rest E.times U (i+1) :=
  (h.board J).residual (Nat.succ_pos _) (h.sameGoal a) (h.free h.clean J i)

end Outlook

end Dossier
end
end GSH.Mixed.Cold

