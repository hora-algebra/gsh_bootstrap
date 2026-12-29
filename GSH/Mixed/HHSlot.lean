module

public import GSH.Mixed.HHCut
public import GSH.Mixed.Geom.HorizonPost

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


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem periods (x : PairAt q q' j j' i i') (y : PairAt q q' j j' h₀ h₁) :
    elapsed (F.changed w) i h₀=elapsed (F.changed v) i' h₁ := by
  have f : Attend (F.changed w) h₀ ↔ Attend (F.changed v) h₁ :=
    ⟨h.attend y,h.symm.attend y.symm⟩
  unfold elapsed
  rw [f]
  have := h.blocks x
  have := h.blocks y
  omega

theorem newer_hit (x : PairAt q q' j j' i i') (y : PairAt q q' j j' h₀ h₁)
    (lt : i<h₀)
    (size : m<p.L.d)
    (small : m<elapsed (F.changed w) i h₀)
    (hit : AtAge (F.changed w) k h₀ m)
    (next : (F.changed w).next q≤h₀) :
    F.newer v h₁ m=(F.newer w h₀ m).map (Transport.item ((j':Int)-j)) := by
  have after := x.left
  have le : k≤h₀ := by rcases hit with k|k <;> omega
  have kNext : (F.changed w).next q≤k := by
    rcases hit with ⟨rfl,_⟩|⟨kh,visit,dur⟩
    · exact next
    apply h.horizon.old.here.separated visit
    have low : i≤k :=
      AtAge.after (.inr ⟨kh,visit,dur⟩) (Nat.le_of_lt lt) small
    have : i≠k := by intro eq;subst i;omega
    omega
  obtain ⟨k',pair⟩ : ∃ k', PairAt q q' j j' k k' := by
    have := h.horizon.root
    exact ⟨(F.changed v).next q'+(k-(F.changed w).next q),h.step kNext (by omega)⟩
  have hit' : AtAge (F.changed v) k' h₁ m := by
    rcases hit with ⟨rfl,rfl⟩|⟨z,b,dur⟩
    · exact .inl ⟨pair.unique y,rfl⟩
    exact .inr ⟨(pair.lt y).mp z,h.attend pair b,(h.periods pair y).symm.trans dur⟩
  rw [Almanac.newer_visit h.horizon.old.ok le hit size,
    Almanac.newer_visit h.horizon.new.ok ((pair.le y).mp le) hit' size,
    h.horizon.post kNext (pair.later (by have := (F.changed w).next_adv q;omega)).2]
  cases F.readPost (erase w) k <;> rfl

end HHSeam
end
end GSH.Mixed.Cold
