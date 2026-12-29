module

public import GSH.Mixed.HHMotion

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace HHSeam
open Dossier
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h

theorem fresh (ok : Equipped J E) (e : PairAt q q' j j' i i')
    (follow : PairAt q q' j j' k k') (before : i≤k)
    (pass : (E.announce w i).isSlot → E.pilot.Qualified E.radius w i)
    (use : J.all w i k=some o) : q<k ∧ J.all v i' k'=some o := by
  by_cases visit : Attend (F.changed w) i
  · have z := use
    rw [J.high_visit h.horizon.old.ok visit] at z
    have gt := (F.line (erase w)).next_adv i
    have := (Almanac.h_valid.mp z).2.1
    have l := e.left
    have lt : q<k := by omega
    exact ⟨lt,(h.highCall ok e visit (follow.later lt).2).symm.trans use⟩
  have slot : (E.announce w i).isSlot := by
    rw [Dispatching.all,ite_eq_right (fun z => visit z.2)] at use
    obtain ⟨a,c,n,rfl⟩ := Dispatching.low_valid use
    exact E.slot.mpr ⟨h.horizon.old.ok,_,n.owned⟩
  have late := (h.distant_slot e.left slot (pass slot)).2
  have low := h.horizon.later
  have := (F.changed w).next_adv q
  have lt : q<i := by omega
  have := (e.later lt).2
  have := (follow.later (by omega)).2
  have := h.horizon.align
  exact ⟨by omega,(h.horizon.part.calls ok late before (by omega) (by omega)).symm.trans use⟩

theorem announce (ok : Equipped J E)
    (shared : SharedPast E w v q q' j j' x₀ x₁ u u')
    (now : PairAt q q' j j' i i')
    (later : role=.old → q<x₀)
    (current : Notice.current J E w u x₀ role i c₀ k o)
    (source : (Notice.sender E w u role i).present) (before : i≤k)
    (seat : Attend (F.changed w) k)
    (pass : role=.slot → E.pilot.Qualified E.radius w i) :
    ∃ c₁ k', PairAt q q' j j' c₀ c₁ ∧ PairAt q q' j j' k k' ∧ q<k ∧
      Notice.current J E v u' x₁ role i' c₁ k' o ∧
      DisclosureAt U ((j':Int)-j) (Notice.sender E w u role i) (Notice.sender E v u' role i') ∧
      (role=.slot → E.pilot.Qualified E.radius v i') := by
  rcases current with ⟨rfl,rfl,rfl,rfl,paid⟩|⟨rfl,rfl,allows,pay⟩
  · have late := later rfl
    obtain ⟨_,g,rfl⟩ := shared.resolve_left (fun z => Nat.not_le_of_gt late z.1)
    have eq₀ := now.unique g
    subst i'
    refine ⟨x₁,x₁,g,g,late,.inl ⟨rfl,rfl,rfl,rfl,paid⟩,?_,by simp⟩
    rw [show (j':Int)-j=x₁-x₀ by have := (g.later late).2;omega]
    exact DisclosureAt.initial U _ _ _
  have act : (E.announce w i).present := by
    rwa [Notice.sender,ite_eq_right (kind_fresh _)] at source
  obtain ⟨first,entry⟩ := h.disclose ok now act
  have same : Queue.kind (E.announce v i')=Queue.kind (E.announce w i) := by
    rw [Queue.kind,Queue.kind,entry.slot]
  obtain ⟨k',follow⟩ := h.visit seat (Nat.le_trans now.left before)
  have passes (a : (E.announce w i).isSlot) := pass ((slot_kind _).mpr a)
  obtain ⟨late,new⟩ := h.fresh ok now follow before passes pay
  refine ⟨_,_,first,follow,late,.inr ⟨same,rfl,h.allows ok now shared act allows,new⟩,?_,?_⟩
  · simpa only [Notice.sender,kind_fresh,ite_false] using entry.toDisclosureAt
  intro yes
  exact (h.qualify now ((slot_kind _).mp yes)).mp (pass yes)


end HHSeam
end
end GSH.Mixed.Cold
