module

public import GSH.Mixed.HHOld
public import GSH.Incidence.Literal

@[expose] public section

/-!
The equality of interval products need not be established
letter by letter on the high seam. Before the common literal
tail the endpoints that can be charged are actual visits.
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
include h


theorem interval (laws : Laws T) (ok : Equipped J E)
    (b : PairAt q q' j j' h₀ h₁)
    (valid : h₀<r → Attend (F.changed w) h₀)
    (e : PairAt q q' j j' i i')
    (a : Attend (F.changed w) i)
    (le : i≤h₀) :
    prod T (between (erase w) i h₀)=prod T (between (erase v) i' h₁) := by
  induction fuel : r-i using Nat.strongRecOn generalizing i i' with
  | ind v₀ ih =>
    by_cases late : r≤i
    · have W := h.horizon.part
      have := W.wide
      have := W.aligned
      have := h.horizon.align
      have := h.horizon.later
      have := (F.changed w).next_adv q
      have := (F.measured _ W.ok).pos
      have := (e.later (by omega)).2
      have := (b.later (by omega)).2
      exact congrArg (prod T) (W.suffix.segment (by omega) (by omega) (by omega) (by omega))
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · rw [b.unique e,between_equal,between_equal]
    have old : (F.changed w).next i=(F.line (erase w)).next i := (h.horizon.oldPending.after _).successor e.left
    have new : (F.changed v).next i'=(F.line (erase v)).next i' := (h.horizon.newPending.after _).successor e.right
    have d := h.high ok e a
    have pace : (F.changed w).next i≤r := a.separated h.horizon.part.prior (by omega)
    have n₀ : (F.changed w).next q≤(F.changed w).next i := by
      rcases Nat.eq_or_lt_of_le e.left with rfl|u
      · exact Nat.le_refl _
      exact Nat.le_trans (h.horizon.old.here.separated a u) (Nat.le_of_lt ((F.changed w).next_adv _))
    have link : PairAt q q' j j' ((F.changed w).next i) ((F.changed v).next i') :=
      h.step n₀ (by rw [old,new];exact d.high.time)
    have first := (F.changed w).next_adv i
    have step : (F.changed w).next i≤h₀ := by
      rcases Nat.lt_or_ge h₀ r with l|l
      · exact a.separated (valid l) lt
      exact Nat.le_trans pace l
    have u : Attend (F.changed w) ((F.changed w).next i) :=
      Orbit.add a (.one (Nat.lt_of_le_of_lt pace h.horizon.part.prior.1) rfl)
    have y := ih (r-(F.changed w).next i) (by omega) link u step rfl
    rw [between_prod laws _ (Nat.le_of_lt first) step,
      between_prod laws _ (Nat.le_of_lt ((F.changed v).next_adv i')) ((link.le b).mp step),y]
    rw [old,new]
    rw [show prod T (between (erase w) i ((F.line (erase w)).next i))=_ from d.high.sum]
    rfl

end HHSeam
end
end GSH.Mixed.Cold
