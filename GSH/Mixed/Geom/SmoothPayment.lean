module

public import GSH.Mixed.Geom.SmoothInsert

@[expose] public section

/-! Payment changes only the historical tags, preserving the
literal line and the smooth prefix through the current site. -/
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


open Dossier
variable {i₁ : Nat}

namespace SmoothSite
variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    (h : SmoothSite F r (attach w (x++y)) (attach v (x'++y')) q)
include h
theorem marks (base : headAt w=headAt v) (len : headAt x=headAt x')
    (le : headAt w+headAt x≤q) (cut : Canonical x) (cut' : Canonical x')
    (z : Mandate p M V) (lo : i≤q) :
    Paid (attach (z.entered F w x y) y) i ↔
      Paid (attach (z.entered F v x' y') y') i := by
  unfold Mandate.entered
  split
  · exact h.inserted base len le cut cut' _ lo
  simp only [attach,full,h.initial_tags lo]


end SmoothSite
namespace SmoothSite
variable (h : SmoothSite F S.first (S.script t) (S₁.script t') q)
include h

theorem stamped (base : S.first=S₁.first) (m : FirstGap t i) (m' : FirstGap t' i₁)
    (eq : S.position t i=S₁.position t' i₁) (le : S.position t i≤q)
    (z : Mandate p M V) (k : Nat) (old : k≤q) :
    Paid ((S.advance F t i z).script (t.drop i)) k ↔
      Paid ((S₁.advance F t' i₁ z).script (t'.drop i₁)) k := by
  have h₀ : SmoothSite F S.first
      (attach S.past (t.take i++t.drop i))
      (attach S₁.past (t'.take i₁++t'.drop i₁)) q := by
    rw [List.take_append_drop,List.take_append_drop];exact h
  have len : headAt (t.take i)=headAt (t'.take i₁) := by
    change S.first+headAt (t.take i)=S₁.first+headAt (t'.take i₁) at eq
    omega
  exact h₀.marks base len le m.2 m'.2 z old

end SmoothSite
end
end GSH.Mixed.Cold

