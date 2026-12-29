module

public import GSH.Mixed.Imprint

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

namespace Late
variable (h : Late F t t' l l')
include h

theorem deep (far : (F.line t).clock s.δ l + 1000*s.δ≤(F.line t).clock s.δ i) :
    l+1000*s.δ≤i := by
  have := (F.measured _ h.old).pos
  rcases Nat.le_total l i with y|y
  · have := (F.line t).at_most s.δ y;omega
  have := (F.line t).ordered s.δ y;omega

theorem send {u₀ : Recent p}
    (far : l+1000*s.δ≤i)
    (eq : q+l'=q'+l)
    (low : r'≤l') (e : RankTrace (F.line t) s.δ u₀ r i j q) :
    ∃ i' j', i+l'=i'+l ∧ j+l'=j'+l ∧
      RankTrace (F.line t') s.δ u₀ r' i' j' q' := by
  have z := (F.measured _ h.old).pos
  have lt := e.2.1
  have up := e.2.2.1
  have a := e.2.2.2.1
  obtain ⟨_,_,⟨live,_⟩,_⟩ := a
  let d := l+2*s.δ
  let d' := l'+2*s.δ
  have road := h.road (r:=d) (r':=d') (by unfold d d';omega)
    (Nat.le_refl _) (by unfold d;omega)

  obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (show d≤i by unfold d;omega)
  obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (show d≤j by unfold d;omega)
  obtain ⟨c,ec⟩ := Nat.exists_eq_add_of_le (show d≤q by unfold d;omega)
  have t₀ : RankTrace (F.line t) s.δ u₀ d (d+a) (d+b) (d+c) := by
    rw [←ea,←eb,←ec]
    exact ⟨by unfold d;omega,e.2⟩
  have v := road.trace (F.measured _ h.old) (F.measured _ h.new) u₀ t₀
  have e' : q'=d'+c := by unfold d d' at *;omega
  rw [e']
  exact ⟨d'+a,d'+b,by unfold d d' at *;omega,by unfold d d' at *;omega,
    by unfold d';omega,v.2⟩

end Late
end
end GSH.Mixed.Cold
