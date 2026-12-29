module

public import GSH.Mixed.HHBooks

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


theorem funds (hx : S.script t=w) (hy : S₁.script t'=v)
    (x : PairAt q q' j j' (S.position t i) (S₁.position t' i'))
    (y : PairAt q q' j j' (S.position t h₀) (S₁.position t' h₁))
    (seat : Attend (F.changed w) (S.position t i))
    (lt : S.position t i<S.position t h₀)
    (next : (F.changed w).next q≤S.position t h₀)
    (cache : Pay.Tape.Shared p.L.d (S₁.uncut F t' i')
      (Transport.tape ((j':Int)-j) (S.uncut F t i))) :
    Pay.Tape.Shared p.L.d (S₁.uncut F t' h₁)
      (Transport.tape ((j':Int)-j) (S.uncut F t h₀)) := by
  subst w v
  intro m size
  unfold Transport.tape
  rw [Dossier.uncut_advance h.horizon.old.ok seat lt size,
    Dossier.uncut_advance h.horizon.new.ok (h.attend x seat) ((x.lt y).mp lt) size,
    ←h.periods x y]
  split
  · next u => exact h.newer x y lt size u next
  · exact cache _ (by omega)


end HHSeam
end
end GSH.Mixed.Cold
