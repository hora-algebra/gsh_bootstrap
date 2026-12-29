module

public import GSH.Mixed.Geom.SmoothMessages

@[expose] public section

/-! The archive table uses high forecasts and every raw port.
A still provisional low opening can therefore be included. -/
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


namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

variable (prompt : F.SmoothPrompt J.S J.B) (voice : E.voice=F.voices U J.prompt)
include prompt voice


theorem looks_one (pos : r≤i) (lt : block (F.changed w) i<block (F.changed w) q)
    (z : Beacon.Past p) (a : Archive.looks E w i z) : Archive.looks E v i z := by
  have d := is_after (w:=w) (F:=F) lt
  rcases a with ⟨s,g⟩|⟨a,u,l,e⟩
  · exact .inl ⟨(h.same_visit (Nat.le_of_lt d)).mp s,g.trans (h.fixed prompt voice pos s lt).1⟩
  exact .inr ⟨a,u.from_smooth h.same (l ▸ d),l,e⟩

theorem looks (pos : r≤i) (lt : block (F.changed w) i<block (F.changed w) q)
    (z : Beacon.Past p) : Archive.looks E w i z ↔ Archive.looks E v i z := by
  refine ⟨h.looks_one prompt voice pos lt z,h.symm.looks_one prompt voice pos ?_ z⟩
  rw [←h.same_block (Nat.le_of_lt (is_after (w:=w) (F:=F) lt)),←h.same_block (Nat.le_refl _)]
  exact lt

theorem batch_equal (site : Attend (F.changed w) q) :
    Archive.batch E w r q=Archive.batch E v r q := by
  funext e d
  apply propext
  constructor
  · rintro ⟨i,lo,lt,eq,yes⟩
    exact ⟨i,lo,lt,by rwa [←h.same_block (Nat.le_of_lt lt),←h.same_block (Nat.le_refl _)],
      (h.looks prompt voice lo (Archive.before_visit site lt) d).mp yes⟩
  rintro ⟨i,lo,lt,eq,yes⟩
  exact ⟨i,lo,lt,by rwa [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_refl _)],
    (h.looks prompt voice lo (Archive.before_visit site lt) d).mpr yes⟩

theorem projected (site : Attend (F.changed w) q) (start : r≤q) (u : Replacement p) :
    Archive.projection E w u r q=Archive.projection E v u r q := by
  unfold Archive.projection
  rw [h.batch_equal prompt voice site,h.same_block (Nat.le_refl _),h.same_block start]

end SmoothSite
end
end GSH.Mixed.Cold

