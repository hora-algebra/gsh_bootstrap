module

public import GSH.Mixed.Parted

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


theorem Parted.travel
    (h : Parted F (attach w t) (attach v t) l l' (headAt w) (headAt v))
    (i j : Nat) (o : Ticket p M V) :
    F.Travel w t i j o ↔ F.Travel v t i j o := by
  have a : headAt w≤point w t i := (bounds w t i).1
  have b : headAt v≤point v t i := (bounds v t i).1
  have nm : F.Normal w t i j o ↔ F.Normal v t i j o := by
    refine and_congr Iff.rfl (and_congr (h.routes.attend _) ?_)
    rw [Almanac.changed,Almanac.changed,current_moves a,current_moves b]
    exact h.road.moves (F.measured _ h.ok) (F.measured _ h.valid) _ _ _
  have en : F.Ending w t i j o ↔ F.Ending v t i j o := by
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [Almanac.changed,Almanac.changed,current_close a,current_close b]
    exact h.road.closes _ _
  rw [Almanac.Travel,Almanac.Travel,nm,en,iff_of_true h.ok h.valid]


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem known (d : a.Known L (erase w)) (start : r≤a.output) :
    ∃ a', a'.Known L (erase v) ∧ a.Shift a' r r' := by
  have := h.wide
  have := (F.measured _ h.ok).pos
  obtain ⟨u,o,e⟩ := h.suffix.known d (by omega)
  obtain ⟨x,y,z⟩ := e
  have := h.aligned
  exact ⟨u,o,x,by omega,by omega⟩

theorem own (old : a.Own c L (erase w)) (start : r≤c.output) :
    ∃ a' c', a'.Own c' L (erase v) ∧ a.Shift a' r r' ∧ c.Shift c' r r' := by
  obtain ⟨a',c',u,s₀,s₁⟩ := h.suffix.own old (by have := h.far start;omega)
  have := h.aligned
  exact ⟨a',c',u,⟨s₀.data,by have := s₀.input;omega,by have := s₀.output;omega⟩,
    ⟨s₁.data,by have := s₁.input;omega,by have := s₁.output;omega⟩⟩

theorem moved (d : a.Shift a' r r') : a.Shift a' l l' :=
  ⟨d.data,h.map d.input,h.map d.output⟩


end Parted
end
end GSH.Mixed.Cold
