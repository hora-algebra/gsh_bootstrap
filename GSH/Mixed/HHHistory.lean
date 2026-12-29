module

public import GSH.Mixed.HHArchive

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem avoids (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (yes : (E.announce w i).present)
    (lt : q'≤k') (test : ∀ k, PairAt q q' j j' k k' → Archive.avoid E w i k (E.announce w i)) :
    Archive.avoid E v i' k' (E.announce v i') := by
  intro d seen
  obtain ⟨k,_,g,_,_⟩ := h.symm.looks ok lt seen
  exact h.avoid ok e yes g.symm (test k g.symm) d seen

omit h in
theorem _root_.GSH.Mixed.Cold.SharedPast.after (e : PairAt q q' j j' i i')
    (old : SharedPast E w v q q' j j' x₀ x₁ u u') (lt : x₀≤i) : x₁≤i' := by
  obtain ⟨b,d,_⟩|⟨_,t,_⟩ := old
  · exact Nat.le_trans d e.right
  exact (t.le e).mp lt

theorem allows (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (old : SharedPast E w v q q' j j' x₀ x₁ u u')
    (yes : (E.announce w i).present)
    (prior : Archive.allows E u.past w x₀ i (E.announce w i)) :
    Archive.allows E u'.past v x₁ i' (E.announce v i') := by
  have d := (h.disclose ok e yes).2
  have t := h.blocks e
  rcases old with ⟨before,low,bar⟩|⟨_,gap,rfl⟩
  · rw [Archive.projected h.horizon.old.ok h.horizon.old.here before e.left] at prior
    rw [Archive.projected h.horizon.new.ok h.horizon.new.here low e.right]
    refine ⟨?_,fun k' l b => h.avoids ok e yes l (fun k f => prior.2 k f.left ((f.lt e).mpr b))⟩
    rw [←bar,←Archive.move_score h.horizon.phase d yes,
      show block (F.changed v) i'-block (F.changed v) q'=
        block (F.changed w) i-block (F.changed w) q by omega]
    exact prior.1
  refine ⟨?_,fun k' l b => h.avoids ok e yes (Nat.le_trans gap.right l) (fun k f =>
    prior.2 k ((gap.le f).mpr l) ((f.lt e).mpr b))⟩
  have := h.blocks gap
  simpa only [archival,pastNeeded,Archive.move_offer (h.phase gap) (d.column yes),
    d.slot,show block (F.changed w) i-block (F.changed w) x₀=
      block (F.changed v) i'-block (F.changed v) x₁ by omega] using prior.1


end HHSeam
end
end GSH.Mixed.Cold
