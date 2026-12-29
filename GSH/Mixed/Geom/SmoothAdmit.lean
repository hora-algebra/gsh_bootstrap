module

public import GSH.Mixed.Geom.SmoothCache

@[expose] public section

/-! Time span, uncut cache and admission at any matching point,
independently of its choice of canonical cut. -/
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
variable (h : SmoothSite F S.first (S.script t) (S₁.script t') q)
include h

theorem span (base : S.first=S₁.first)
    (eq : S.position t i=S₁.position t' i₁) (le : S.position t i≤q) :
    S.span F t i=S₁.span F t' i₁ := by
  have lo : S.first≤S.position t i := (Journal.bounds ..).1
  rw [Dossier.span,Dossier.span,capElapsed,capElapsed,ite_eq_left h.first,ite_eq_left h.second,
    ←base,←eq,h.same_elapsed lo le]

theorem uncut (base : S.first=S₁.first) (cache : S.cache=S₁.cache)
    (eq : S.position t i=S₁.position t' i₁) (le : S.position t i≤q) :
    S.uncut F t i=S₁.uncut F t' i₁ := by
  rw [Dossier.uncut,Dossier.uncut,h.span base eq le,h.same_newer le,
    eq,Dossier.table,Dossier.table,cache]

theorem admit (base : S.first=S₁.first) (cache : S.cache=S₁.cache)
    (eq : S.position t i=S₁.position t' i₁) (le : S.position t i≤q)
    (z : Mandate p M V) :
    S.admitted F t i z ↔ S₁.admitted F t' i₁ z := by
  rw [Dossier.admitted,Dossier.admitted,h.span base eq le,
    aperture,aperture,h.uncut base cache eq le]

end SmoothSite
end
end GSH.Mixed.Cold

