module

public import GSH.Mixed.HHInput
public import GSH.Mixed.Geom.HorizonPost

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


theorem StableHigh.symm (h : StableHigh J E t t' i i' j j') :
    StableHigh J E t' t i' i j' j := by
  refine ⟨⟨h.high.sum.symm,h.high.signal.symm,h.high.amount.symm,h.high.time.symm,
    h.high.first.symm,h.high.both.symm⟩,?_,?_⟩
  · have z := congrArg (U.channel.table.store ((j:Int)-j')) h.signs.1
    simp only [Forecast.Table.store_twice,Int.zero_add,show (j':Int)-j+((j:Int)-j')=0 by omega] at z
    exact z.symm
  · have z := congrArg (U.channel.table.offer ((j:Int)-j')) h.signs.2
    simp only [Forecast.Table.offer_twice,Int.zero_add,show (j':Int)-j+((j:Int)-j')=0 by omega] at z
    exact z.symm


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h

theorem symm : HHSeam J E v w q' q j' j l' l r' r := by
  have root := h.horizon.root
  have align := h.horizon.align
  refine ⟨h.horizon.symm,h.suffix.symm,by have := h.distant;omega,?_,h.first.symm,?_⟩
  · intro ok
    have := h.first.high.first
    have := h.anchor (h.first.high.both.mpr ok)
    omega
  intro i' i after before pos yes
  apply StableHigh.symm
  exact h.following i i' (by omega) (by omega) pos.symm
    (h.horizon.roads.symm.move after (by omega) yes)

end HHSeam
end
end GSH.Mixed.Cold
