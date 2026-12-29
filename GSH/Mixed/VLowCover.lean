module

public import GSH.Mixed.VTimely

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}


theorem Phase.low_adequate (ph : Phase J E v S w t)
    (draw : (J.pages E S.past S.start).draw t key slot=some o)
    (low : o.plan=.low π m goal)
    (way : VPath F (S.script t) r (S.position t slot) m) :
    Adequate F S t r := by
  cases key with
  | zero =>
    obtain ⟨rfl,ticket⟩ := Dispatching.ordered_base.mp draw
    obtain ⟨f,hold,remaining⟩ := Option.bind_eq_some_iff.mp ticket
    cases f with
    | inl => cases remaining;contradiction
    | inr a =>
      obtain ⟨age,letter,price⟩ := a
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp remaining
      cases low
      obtain ⟨_,_,_,_,found,_⟩ := ph.reached.valid_V hold
      obtain ⟨r',a,ur⟩ := ph.wholeAt ph.entire found
      have eq : r=r' := way.on.unique a.on
      exact eq.symm ▸ ur
  | succ i =>
    have late := (Dispatching.ordered_slot.mp draw).2.2.2.2
    obtain ⟨rfl,early⟩ := debit_after late low way.endpoint.alive
    have lo : S.first<S.position t slot := Nat.lt_of_le_of_lt (bounds S.past t i).1 early
    have z : r=S.position t slot := way.step
    exact fun bad => (Nat.not_le_of_gt lo (z ▸ bad)).elim


end Dossier
end
end GSH.Mixed.Cold

