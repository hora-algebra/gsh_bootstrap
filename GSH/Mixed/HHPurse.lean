module

public import GSH.Mixed.HHCash
public import GSH.Mixed.FreshTable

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


namespace Dossier

structure Purse (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t t' : Incidence.Program α M V D₀ b Aux g.d)
    (h₀ h₁ : Nat) (δ : Int) : Prop where
  time : S.position t h₀+δ=S₁.position t' h₁
  positive : 0<S.span F t h₀ ∧ 0<S₁.span F t' h₁
  funds : Pay.Tape.Shared p.L.d (S₁.uncut F t' h₁)
    (Transport.tape δ (S.uncut F t h₀))

namespace Purse
variable (cash : Purse F S S₁ t t' h₀ h₁ δ)
include cash


theorem rate : EqAt U δ (S.place t h₀) (S₁.place t' h₁) := by
  rw [EqAt,place,place,Int.emod_emod]
  conv => rhs;rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  rw [←cash.time]
  congr 1
  omega

theorem amount (d : Mandate p M V) :
    S₁.aperture F t' h₁ d=Transport.tape δ (S.aperture F t h₀ d) := by
  rw [aperture,aperture,←Transport.cut]
  funext m
  rw [Pay.Tape.cut,Pay.Tape.cut]
  split
  · next low => exact cash.funds m (Nat.lt_of_lt_of_le low (Register.width _ _))
  rfl

theorem ready (d : Mandate p M V) :
    S.admitted F t h₀ d ↔ S₁.admitted F t' h₁ d := by
  have u : d.mode≠Pay.Mode.terminalV → 0<S.span F t h₀ ∧ 0<S₁.span F t' h₁ :=
    fun _ => cash.positive
  rw [admitted,admitted,cash.amount,Transport.mode,same_ready u]
  
theorem paid (d : Mandate p M V) :
    S₁.install F t' h₁ d=(S.install F t h₀ d).map (Transport.child δ) := by
  rw [install,install,cash.amount,Transport.install cash.rate]

theorem renewed (d : Mandate p M V) :
    (S.advance F t h₀ d).start=(S₁.advance F t' h₁ d).start := by
  dsimp only [advance]
  rw [cash.paid,Transport.next cash.rate]

theorem table (d : Mandate p M V) :
    (S₁.advance F t' h₁ d).table=Transport.tape δ (S.advance F t h₀ d).table := by
  dsimp only [Dossier.table,advance]
  rw [cash.paid,cash.amount,Transport.carry,Transport.reenter]


end Purse
end Dossier
end
end GSH.Mixed.Cold
