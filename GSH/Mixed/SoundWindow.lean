module

public import GSH.Mixed.SoundArrival

@[expose] public section

/-! Passage of the unpaid interval through a spelling change. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}


open GSH.Bidding
namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

theorem unpaid (start : r≤q) (pre : i≤q) (k : Unpaid F w i q m) :
    Unpaid F v i q m := by
  refine ⟨h.second,?_,?_⟩
  · intro a early mark
    rcases Nat.lt_or_ge q a with l|l
    · exact h.following a (Nat.lt_of_le_of_lt start l) mark
    exact k.pending a early ((h.tags a l).mpr mark)
  rw [←h.same_block pre,←h.same_block (Nat.le_refl _)]
  exact k.free

theorem ready (start : r≤q) (pre : i≤q) (k : Unpaid F w i q (m+1))
    (seen : Attend (F.changed w) q) : F.RegularArrival v q := by
  have z := h.unpaid start pre k
  apply Dossier.regular_of_absent ((h.same_visit (Nat.le_refl _)).mp seen)
  intro pos
  apply z.pending
  rcases z.free with rfl|clock
  · exact pos
  apply Nat.lt_of_le_of_ne pre
  rintro rfl
  omega

end SmoothSite
end
end GSH.Mixed.Cold
