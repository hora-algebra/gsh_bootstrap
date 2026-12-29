module

public import GSH.Mixed.PartedEnd
public import GSH.Mixed.Coincide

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


structure Joined (E : Ledger F)
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (l l' r r' : Nat) : Prop where
  rear : Rear E (S.script t) (S₁.script t) l l' r r' S.first S₁.first
  state : S.start=S₁.start
  cash : S₁.table=Transport.tape (S.shift S₁) S.table


namespace Joined
variable (h : Joined E S S₁ t l l' r r')
include h


theorem now (ok : Equipped J E) : Sounding J E S S₁ t := by
  refine ⟨⟨h.rear.choir ok,h.state⟩,?_,h.rear.endPart.travel⟩
  intro i j le
  have e : S.first≤S.position t i := (bounds S.past _ i).1
  apply h.rear.endPart.calls ok e (point_order S.past t le)
  · unfold position first point
    omega
  unfold position first point
  omega

theorem amounts : Currency F S S₁ t :=
  Currency.of_entries h.rear.endPart.entries h.cash

theorem coincide (ok : Equipped J E) : Coincide J E S S₁ t :=
  ⟨h.now ok,h.amounts,h.rear.endPart.balance J⟩

theorem same (j : Nat) (d : Mandate p M V) :
    (S.advance F t j d).start=(S₁.advance F t j d).start := h.amounts.renewed _ _

theorem after (j : Nat) (d : Mandate p M V) :
    (S₁.advance F t j d).table=Transport.tape
      ((S.advance F t j d).shift (S₁.advance F t j d)) (S.advance F t j d).table := by
  rw [shift_after,h.amounts.table]


end Joined

end Dossier
end
end GSH.Mixed.Cold

