module

public import GSH.Mixed.HHPrice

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


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem hearing (laws : Laws T) (ok : Equipped J E)
    (shared : SharedPast E w v q q' j j' x₀ x₁ u u')
    (older : x₀≤q → Queue.table J E w x₀ q u=Queue.table J E v x₁ q' u')
    (d : Hearing J E w u x₀ role i c₀ k h₀ o)
    (after : q<h₀)
    (ready : Pending w x₀)
    (dur : block (F.changed w) q≤block (F.changed w) i+capacity p)
    (life : (Notice.sender E w u role i).life≤capacity p)
    (advance : ∀ n m, o.plan.aim.target=.general n m → q<(F.changed w).chart.step k n)
    (hit : h₀<r → Attend (F.changed w) h₀) :
    ∃ i' c₁ k' h₁ o', PairAt q q' j j' h₀ h₁ ∧
        Hearing J E v u' x₁ role i' c₁ k' h₁ o' ∧
        Dossier.bill T w k h₀ o=Dossier.bill T v k' h₁ o' := by
  by_cases a : i<q ∨ i=q ∧ role=.old
  · have pre : x₀≤q := Nat.le_trans d.past (by rcases a with b|b <;> omega)
    obtain ⟨order,rfl,claim⟩ := d.remember h.horizon.old ready a after dur life
    have prev := claim.recorded h.horizon.old
    rw [older pre,h.horizon.east] at prev
    obtain ⟨i',k',o',game⟩ := prev
    obtain ⟨c₁,other⟩ := game.read h.horizon.new
    obtain ⟨h₁,s,new⟩ := h.priorHearing claim other ok d after advance
    have at₀ : PairAt q q' j j' q q' := .inl ⟨rfl,rfl⟩
    have rate := h.interval laws ok s hit at₀ h.horizon.old.here (Nat.le_of_lt after)
    refine ⟨_,_,_,_,_,s,new,?_⟩
    rw [Dossier.bill,Dossier.bill,between_prod laws _ claim.before (Nat.le_of_lt after),
      between_prod laws _ other.before s.right,rate,equalPlan claim other,equalDebt claim other]
  have low : q≤i := by omega
  have special : role=.old → q<x₀ := by
    intro eq
    rcases d.issue with ⟨_,z,_⟩|y
    · have : i≠q := fun h => a (.inr ⟨h,eq⟩)
      omega
    exact (Dossier.kind_fresh _ (y.1.trans eq)).elim
  obtain ⟨i',c₁,k',h₁,e,_,s,new⟩ := h.freshHearing ok shared low special d
  refine ⟨_,_,_,_,_,s,new,?_⟩
  rw [Dossier.bill,Dossier.bill,h.interval laws ok s hit e d.seat (Nat.le_of_lt d.target.1)]

end HHSeam
end
end GSH.Mixed.Cold
