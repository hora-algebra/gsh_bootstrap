module

public import GSH.Mixed.HHAccount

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


namespace Transport

theorem shift_zero (U : GSH.Beacon.Tables p) (x : Position p) :
    x.shift 0=x := by
  apply Position.ext
  rw [Position.shifted U.channel]
  simp only [Forecast.Table.shift,Channels.table,Int.sub_zero,Position.address]
  congr 1 <;> apply Int.emod_eq_of_lt <;> omega

theorem restore (h : EqAt U δ i i')
    (e : entry (-(i:Int)) y₀=entry (-(i':Int)) y₁) :
    y₁=entry δ y₀ := by
  cases y₀ with
  | inr x => cases y₁ <;> simp_all [entry]
  | inl x =>
    cases y₁ with
    | inr z => contradiction
    | inl z =>
      simp only [entry,post,Sum.inl.injEq,Prod.mk.injEq,Int.neg_neg] at e
      simp only [entry,post,Sum.inl.injEq]
      refine Prod.ext ?_ e.2.symm
      have r := congrArg (fun a : Position p => a.shift (-(i':Int)))
        (e.1.symm.trans (shift_eq h x.1).symm)
      rw [Position.twice U.channel z.1,Position.twice U.channel (x.1.shift _),
        show (i':Int) + -(i':Int)=0 by omega,shift_zero U,shift_zero U] at r
      exact r

end Transport
end
end GSH.Mixed.Cold
