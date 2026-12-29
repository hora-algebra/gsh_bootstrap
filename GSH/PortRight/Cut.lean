module

public import GSH.PortRight.Service

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

namespace Actual
variable (e : Actual J E W a c l u₀ u₁ rest k ω v₀ v₂ S x y i)
include e


theorem split :
    ∃ h, h≤(x++y).length ∧ erase S.past++(x++y).take h=u₁ ∧ (x++y).drop h=rest := by
  have text := e.text
  rw [write_erase] at text
  have past : headAt (erase S.past)≤headAt u₁ := by
    rw [erase_head,←e.stage.width]
    exact e.toPortIssue.arm_order
  have length : (erase S.past).length≤u₁.length := by
    have h := e.at_stage.canonical.index_eq (x++y)
    rw [text,index_first past] at h
    exact h ▸ index_le u₁ (headAt (erase S.past))
  refine ⟨u₁.length-(erase S.past).length,?_,?_,?_⟩
  · have q := congrArg List.length text
    simp only [List.length_append] at q ⊢
    omega
  · have eq := congrArg (List.take u₁.length) text
    rwa [List.take_append,List.take_of_length_le length,List.take_left] at eq
  · have eq := congrArg (List.drop u₁.length) text
    rwa [List.drop_append,List.drop_eq_nil_of_le length,List.nil_append,List.drop_left] at eq

end Actual

end PortRight
end
end GSH.Mixed.Cold

