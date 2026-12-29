module

public import GSH.Mixed.HHJoint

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


theorem HHInput.held_now (e : HHInput J E Θ S x t q)
    (setup : HHSetup J E Θ) (att : Attend (F.changed (S.script (x++t))) q) :
    HHRun J E S x t q := by
  have pos : S.held x=q := e.position
  refine ⟨e.arrived,e.cut,by rw [pos];exact Nat.le_refl _,by rwa [pos],e.noPay,?_,by rw [pos];omega,e.margin⟩
  intro key h d won gen lo bound
  exact e.safe won gen lo (by have := setup.buffer;omega)

theorem HHJoint.start (setup : HHSetup J E Θ)
    (a₁ : HHInput J E Θ S x t q) (a₂ : HHInput J E Θ S₁ x' t' q')
    (h : HHSeam J E (S.script (x++t)) (S₁.script (x'++t')) q q' j j' l l' r r')
    (ink : Ink.physical J E (S.script (x++t)) S.first q S.start S.cache z₁ =
      Ink.physical J E (S₁.script (x'++t')) S₁.first q' S₁.start S₁.cache z₂) :
    HHJoint J E S x t S₁ x' t' q q' j j' l l' r r' ∧ z₁=z₂ := by
  have pos : S.held x=q := a₁.position
  have pos' : S₁.held x'=q' := a₂.position
  simp only [Ink.physical,Ink.mk.injEq] at ink
  refine ⟨⟨a₁.held_now setup h.horizon.old.here,a₂.held_now setup h.horizon.new.here,h,
    .inl ⟨pos,pos'⟩,.inl ⟨?_,?_,ink.2.1⟩,fun _ => ink.2.2.2.2,?_⟩,ink.1⟩
  · rw [←pos,held];omega
  · rw [←pos',held];omega
  have e := ink.2.2.1
  rw [←pos,←pos',←at_held S x t,←at_held S₁ x' t',
    Ink.cache_eq,Ink.cache_eq] at e
  have phase := h.horizon.phase
  rw [←pos,←pos',←at_held S x t,←at_held S₁ x' t'] at phase
  exact Transport.decode phase (uncut_entries ..) (uncut_entries ..) e


end Dossier
end
end GSH.Mixed.Cold

