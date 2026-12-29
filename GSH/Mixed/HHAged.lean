module

public import GSH.Mixed.HHUnpack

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


namespace Hearing
variable (call : Hearing J E w u x₀ role i c₀ k h₀ o)
include call


theorem earlier (now : Frontier E w q) (ready : Pending w x₀)
    (lt : i<q ∨ i=q ∧ role=.old) :
    (c₀<q ∨ c₀=q ∧ role=.old) ∧ k≤q := by
  rcases call.issue with ⟨_,_,rfl,rfl,_⟩|⟨rfl,rfl,_,claim⟩
  · exact ⟨lt,by rcases lt with a|a <;> omega⟩
  have fresh := Dossier.kind_fresh (E.announce w i)
  have low := lt.resolve_right fun h => fresh h.2
  by_cases slot : (E.announce w i).isSlot
  · have seen := call.passed ((Dossier.slot_kind _).mpr slot)
    obtain ⟨a,c,n,rfl,eq⟩ := PortRef.Owned.spots (E.owns slot).2
    have yes := (EchoTable.Early.actual now low n).mp seen
    have z := Dossier.all_early call.ok ready call.past claim
    have x : block (F.changed w) a.output≤block (F.changed w) c.output :=
      (F.changed w).label_mono n.order
    have := now.large
    have := yes.2.1
    exact ⟨.inl (by rw [←eq];exact yes.order),
      Nat.le_of_lt (CommonSite.is_after (w:=w) (F:=F) (by omega))⟩
  have active := call.source
  rw [Notice.sender,ite_eq_right fresh] at active
  have seat := ((E.visit slot).mp active).2
  rw [J.high_visit now.ok seat] at claim
  have next : (F.changed w).next i=k :=
    ((ready.after _).successor call.past).trans (Almanac.h_valid.mp claim).2.1
  exact ⟨.inl (by rwa [E.plain slot]),by rw [←next];exact seat.separated now.here low⟩


end Hearing
end
end GSH.Mixed.Cold
