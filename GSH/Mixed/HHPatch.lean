module

public import GSH.Mixed.HHRetag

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


theorem patch (h : Parted F (S.script t) (S₁.script t') l l' r r')
    (left : Canonical (erase S.past)) (right : Canonical (erase S₁.past))
    (old : FirstGap t i) (new : FirstGap t' i') (cut : FirstGap t k) (cut' : FirstGap t' k')
    (start : S.position t i+r'=S₁.position t' i'+r)
    (finish : S.position t k+r'=S₁.position t' k'+r)
    (low : r≤S.position t i)
    (att : Attend (F.changed (S.script t)) (S.position t i))
    (lt : S.position t i<S.position t k)
    (scope₀ : S.position t i=S.first ∨
      (F.line (erase (S.script t))).chart.step (S.position t i) p.hist<S.position t k)
    (scope₁ : S₁.position t' i'=S₁.first ∨
      (F.line (erase (S₁.script t'))).chart.step (S₁.position t' i') p.hist<S₁.position t' k')
    (d : Mandate p M V) :
    Parted F ((S.advance F t k d).script (t.drop k))
      ((S₁.advance F t' k' d).script (t'.drop k')) l l' r r' := by
  have lt' : S₁.position t' i'<S₁.position t' k' := by omega
  rw [retag old lt scope₀,retag new lt' scope₁]
  have earlier : i≤k := Nat.le_of_not_gt fun e =>
    Nat.not_le_of_gt lt (Journal.point_order _ _ (Nat.le_of_lt e))
  have later : i'≤k' := Nat.le_of_not_gt fun e =>
    Nat.not_le_of_gt lt' (Journal.point_order _ _ (Nat.le_of_lt e))
  have far : l<S.position t i := by
    have := h.wide
    have := (F.measured _ h.ok).pos
    omega
  have eq := h.suffix.segment (h.map start) (h.map finish) far (Nat.lt_trans far lt)
  rw [slice_at left old cut,slice_at right new cut'] at eq
  have end₀ := residual h.suffix left right cut cut' (h.map finish) (Nat.lt_trans far lt)
  rw [←eq,←end₀]
  refine Parted.update ?_ ?_ ?_ ?_ d
  · rw [split_script S t _ _ earlier,eq,end₀,split_script S₁ t' _ _ later]
    exact h
  · rw [length_at,length_at]
    exact start
  · rw [length_at]
    exact low
  · rw [split_script S t _ _ earlier,length_at]
    exact att


end Dossier
end
end GSH.Mixed.Cold

