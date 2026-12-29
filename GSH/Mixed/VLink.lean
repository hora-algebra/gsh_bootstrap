module

public import GSH.Mixed.VCross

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

def VLink (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (l t : Incidence.Program α M V D₀ b Aux g.d)
    (k q : Nat) (π : LowPlan p M V)
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d) :=
  ∀ ⦃right S₁ y⦄, VCross J E v l right t k q π S₁ y →
    ∀ z, S.resume J E x (rest v q) z=
      (S₁.advance F (y++rest v q) y.length (.low π 0 π.goal)).value J E (rest v q) z

theorem VLink.writes (h : VLink J E v l t k q π S x)
    (read : ((J.press E A phi).agenda.queries L).Reader)
    (test : ((J.press E A phi).agenda.queries L).Tests)
    (cover : Covered J E A) (laws : Laws T)
    (state : Located J E v q S w x)
    (text : erase v=l++t) (before : headAt l<q)
    (target : π.target=some name) (val : z₁=vAmount read l v q z₀') :
    VOutcome J E read l t k q π z₀' z₁ := by
  intro right same active post S₁ x₁ y₁ i j start old paid
  obtain ⟨y,k₀,e⟩ := paid.vCross laws before target text same active post old
  rw [e,←h k₀,state.vAmount_read read test cover laws text before,val]

theorem vAmount.eq (same : prior v q=prior v' q) :
    vAmount read l v q z₀'=vAmount read l v' q z₀' := by
  unfold vAmount
  rw [same]


end Dossier
end
end GSH.Mixed.Cold

