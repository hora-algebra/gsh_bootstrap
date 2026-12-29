module

public import GSH.Mixed.HHOpen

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

variable {d₁ : Bid p M V} {role' : Control.Role} {i₂ k₂ : Nat}

namespace Dossier


theorem invert (U : GSH.Beacon.Tables p) (j j' : Nat)
    (x : Pay.Packet (Content p M V)) :
    Transport.item ((j:Int)-j') (Transport.item ((j':Int)-j) x)=x := by
  obtain ⟨goal,data⟩ := x
  cases data with
  | inr y => rfl
  | inl y =>
    dsimp only [Transport.item,Transport.entry,Transport.post]
    rw [Position.twice U.channel,
      show -((j':Int)-j)+ -((j:Int)-j')=0 by omega,Transport.shift_zero U]


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem symm : HHJoint J E S₁ x' t' S x t q' q j' j l' l r' r := by
  refine ⟨a₁.right,a₁.left,a₁.seam.symm,a₁.pair.symm,?_,?_,?_⟩
  · rcases a₁.record with ⟨x,y,e⟩|⟨x,k,e⟩
    · exact .inl ⟨y,x,e.symm⟩
    exact .inr ⟨(k.later x).1,k.symm,e.symm⟩
  · intro z
    rcases a₁.record with x|⟨x,k,_⟩
    · exact (a₁.past x.1).symm
    have := (k.later x).1
    omega
  intro m size
  unfold Transport.tape
  rw [a₁.cache m size]
  unfold Transport.tape
  cases S.uncut F (x++t) x.length m with
  | none => rfl
  | some x => rw [Option.map_some,Option.map_some,invert U]


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

