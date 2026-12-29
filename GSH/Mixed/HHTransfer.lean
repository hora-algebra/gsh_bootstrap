module

public import GSH.Mixed.HHBill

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


open Dossier

namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem endNotice (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (yes : (E.announce w i).present) (check : endSignal E w i (E.closeAt w i)) :
    endSignal E v i' (E.closeAt v i') := by
  obtain ⟨close,sender⟩ := h.disclose ok e yes
  intro y before slot
  have live := (slot_live slot).1
  obtain ⟨k,f,_,mark⟩ := h.symm.active ok
    (Nat.le_trans close.right (Nat.le_of_lt before)) live
  have sign := (h.disclose ok f.symm (mark.present.mp live)).2
  obtain ⟨low,g⟩ := check k ((close.lt f.symm).mpr before) (mark.slot.mp slot)
  have := h.blocks f.symm
  have := h.blocks close
  have := sender.life
  exact ⟨by omega,(same_signed (sender.row yes) (sign.column (mark.present.mp live))).mp g⟩

theorem transfer (ok : Equipped J E)
    (shared : SharedPast E w v q q' j j' x₀ x₁ u u')
    (after : r≤i) (order : SignOff J E w u x₀ i k o) :
    ∃ i' k', k+r'=k'+r ∧ SignOff J E v u' x₁ i' k' o := by
  have low := Nat.le_trans h.horizon.later after
  have source := (slot_live order.slot).1
  obtain ⟨i',e,_,mark⟩ := h.active ok
    (Nat.le_trans (Nat.le_of_lt ((F.changed _).next_adv _)) low) source
  have eq : i+r'=i'+r := by
    have := h.horizon.align
    have := (e.later (Nat.lt_of_lt_of_le ((F.changed w).next_adv _) low)).2
    omega
  let k' := i'+(k-i)
  have first := order.early
  have eq' : k+r'=k'+r := by unfold k';omega
  have bound : k'≤headAt v := by
    have := h.horizon.part.size
    have := order.bound
    omega
  refine ⟨i',k',eq',h.horizon.new.ok,shared.after e order.past,mark.slot.mp order.slot,
    h.allows ok e shared source order.allows,?_,by omega,bound,order.regular,
    ⟨order.closes.1,?_⟩,?_,h.endNotice ok e source order.ahead⟩
  · rw [←h.horizon.part.calls ok after first eq eq']
    exact order.call
  · intro act m cap
    have lo := Nat.le_trans after first
    have active := (h.horizon.part.live lo eq').mpr act
    exact h.horizon.part.routes.capAt lo eq' h.horizon.part.stop (Nat.le_refl _)
      (order.closes.2 active m cap)
  have := h.blocks e
  have := h.blocks h.finish
  have := order.window
  omega


end HHSeam
end
end GSH.Mixed.Cold
