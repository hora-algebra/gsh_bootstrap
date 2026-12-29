module

public import GSH.Mixed.HHRow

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
  (claim : StoredClaim J E w q x₀ u e₀ i c₀ k o)
  (other : StoredClaim J E v q' x₁ u' e₀ i' c₁ k' o')
include h claim other


theorem priorForward (ok : Equipped J E) (last : PairAt q q' j j' h₀ h₁)
    {gen : Bool} (earlier : Notice.forward E w
      (Notice.sender E w u e₀.role i) e₀.role c₀ h₀ gen) :
    Notice.forward E v (Notice.sender E v u' e₀.role i') e₀.role c₁ h₁ gen := by
  intro t first before yes mode test
  rcases Nat.lt_or_ge t q' with low|late
  · exact (Queue.expectation other.origin other.finish (Nat.le_of_lt low) yes mode).mp
      (other.seen t first low)
  obtain ⟨z,g,_,sig⟩ := h.symm.active ok late yes
  have pos := g.symm
  have := h.blocks pos
  have := h.blocks last
  have := claim.origin.2.2.1
  have := other.origin.2.2.1
  have := claim.finish
  have := other.finish
  have visible := sig.present.mp yes
  have fire := (h.disclose ok pos visible).2
  have permit : ¬(Queue.crossed e₀.role (E.announce w z).isSlot ∧
      block (F.changed w) z≤block (F.changed w) c₀+E.times.near) := by
    rw [fire.slot]
    exact fun x => mode ⟨x.1,by omega⟩
  have req : ¬Notice.excused gen (block (F.changed w) h₀)
      (block (F.changed w) z) (E.announce w z) := by
    rw [Notice.excused,fire.slot]
    exact fun x => test ⟨x.1,x.2.1,by omega⟩
  have fst : Notice.first e₀.role c₀ z := claim.toLater pos.left
  obtain ⟨short,signed⟩ := earlier z fst ((pos.lt last).mpr before) visible permit req
  exact ⟨by omega,(h.prior_sign claim other fire visible).mp signed⟩


end HHSeam
end
end GSH.Mixed.Cold
