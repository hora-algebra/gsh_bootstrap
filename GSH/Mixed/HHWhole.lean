module

public import GSH.Mixed.HHMoney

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

variable {P : Line} {m₂ m₃ : Nat} {z₀' : Mandate p M V}
    {C₀ C₁ : Pay.Tape (Content p M V)}
    {y₀ y₁ : Content p M V}

variable {d₁ : Bid p M V} {role' : Control.Role} {i₂ k₂ : Nat}

namespace Dossier


theorem debt (v : Journal α M (Record D₀ M V b Aux) g.d)
    (lo : i≤headAt v) :
    between (erase v) i (headAt v) ++ rest v (headAt v) = rest v i := by
  have a := index_mono (erase v) lo
  unfold between rest
  rw [List.drop_take]
  conv =>
    lhs;rhs
    rw [← Nat.add_sub_of_le a,←List.drop_drop]
  rw [List.take_append_drop]

theorem nowRest (e : Arrived J E S (x++t)) (cut : Canonical x) :
    rest (S.script (x++t)) (S.held x)=t := by
  rw [rest,←at_held S x t,drop_at e.canonical ((FirstGap.split _ _).mpr cut),List.drop_left]

theorem _root_.GSH.Mixed.Cold.Parted.lastRest (h : Parted F w v l l' r r') :
    rest w (headAt w)=rest v (headAt v) := by
  have := h.wide
  have := h.end_le
  have := (F.measured _ h.ok).pos
  exact h.suffix.fullAfter (h.map h.size) (by omega)


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem prod_eq (op : Operating J E) : prod T t=prod T t' := by
  have h := a₁.seam.horizon.part
  have lo : S.held x≤headAt (S.script (x++t)) := by
    rw [←at_held S x t];exact (bounds ..).2
  have k := a₁.seam.interval op.laws op.equipped a₁.seam.finish
    (fun late => False.elim (Nat.not_le_of_lt late h.end_le)) a₁.pair a₁.left.here lo
  have hi := (a₁.pair.le a₁.seam.finish).mp lo
  rw [←nowRest a₁.left.arrived a₁.left.cut,←nowRest a₁.right.arrived a₁.right.cut,
    ←debt _ lo,←debt _ hi,prod_append op.laws,prod_append op.laws,k,h.lastRest]

theorem idle (op : Operating J E)
    (silence : S.Quiet J E (x++t) ((x++t).length+1))
    (silence' : S₁.Quiet J E (x'++t') ((x'++t').length+1))
    (z : V) : S.resume J E x t z=S₁.resume J E x' t' z := by
  rw [unpaid silence op.laws z,unpaid silence' op.laws z,levy,levy,a₁.prod_eq op,a₁.balance]


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

