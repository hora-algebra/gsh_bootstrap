module

public import GSH.Mixed.HHResidual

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


theorem untouched (empty : seals x=0) : Through (x++t) ↔ Through t := by
  constructor
  · intro u
    have p : 0<t.length := by
      have a := u.count
      rw [seals_append,empty] at a
      have y : t≠[] := fun z => by rw [z,seals_nil] at a;contradiction
      exact List.length_pos_iff.mpr y
    exact Hot.ending p u
  rintro ⟨s,j,k,z,rfl,c,w⟩
  exact ⟨x++s,j,k,z,by simp,by rw [seals_append,empty,c],w⟩

theorem script_end (old : Arrived J E S t) :
    Through (erase (S.script t)) ↔ Through t := by
  simp only [script,attach,erase_add,returns,untouched old.clear]

theorem _root_.GSH.Mixed.Cold.Late.reaches (u : Late F t t' l l')
    (a : One t) (b : One t') (width : l<headAt t) :
    Through t ↔ Through t' := by
  obtain ⟨i,j,c,rfl,rfl,rfl,rfl,_⟩ := u
  have ne : c≠[] := by intro eq;rw [eq,List.append_nil] at width;omega
  have ka : seals i=0 := Classical.byContradiction fun y => a ⟨_,_,rfl,y,ne⟩
  have kb : seals j=0 := Classical.byContradiction fun y => b ⟨_,_,rfl,y,ne⟩
  rw [untouched ka,untouched kb]

theorem _root_.GSH.Mixed.Cold.Parted.end_le (h : Parted F w v l l' r r') :
    r≤headAt w := by
  have := Dispatching.bound F w h.ok
  have := h.prior.1
  omega


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem closed : Through (x++t) ↔ Through (x'++t') := by
  rw [←script_end a₁.left.arrived,←script_end a₁.right.arrived]
  have h := a₁.seam.horizon.part
  apply h.suffix.reaches
  · simpa only [script,attach,erase_add,returns] using a₁.left.arrived.segment.2
  · simpa only [script,attach,erase_add,returns] using a₁.right.arrived.segment.2
  rw [erase_head]
  have := h.end_le
  have := h.wide
  have := (F.measured _ h.ok).pos
  omega

theorem balance : J.balance S.past (x++t)=J.balance S₁.past (x'++t') := by
  have u := a₁.seam.horizon.part
  rw [Dispatching.balance,Dispatching.balance,a₁.closed]
  split
  · exact u.fallback J u.end_le
  rfl

theorem price (op : Operating J E)
    (h : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀) :
    prod T (t.take (h₀-x.length))=prod T (t'.take (h₁-x'.length)) := by
  have k := a₁.seam.interval op.laws op.equipped h.link (a₁.earlySeat h)
    a₁.pair a₁.left.here (Nat.le_of_lt (a₁.left.past h.old h.left))
  rwa [consumption a₁.left.arrived.canonical a₁.left.cut h.left,
    consumption a₁.right.arrived.canonical a₁.right.cut h.right] at k


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

