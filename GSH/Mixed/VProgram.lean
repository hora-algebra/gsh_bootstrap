module

public import GSH.Mixed.WatchFree
public import GSH.Mixed.Geom.RangeSelect
public import GSH.PortBasis.Send

@[expose] public section

/-! Uniform alternative service at a small right port. A fixed donor
and scalar determine the target, installation and new scalar before
the receiving history or the far continuation is specified. -/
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

def VOutcome (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E A phi).agenda.queries L).Reader)
    (l t : Incidence.Program α M V D₀ b Aux g.d) (k q : Nat)
    (π : LowPlan p M V) (z₀ z : V) :=
  ∀ ⦃r⦄, LowParallel F l r t k →
    (F.line (r++t)).site (headAt r+Tape.prospect s k t) →
    (F.line (r++t)).post (headAt r+Tape.prospect s k t) →
    ∀ ⦃S x y i j start⦄, (∃ h, h≤(x++y).length ∧
      erase (Dossier.past S)++(x++y).take h=r ∧ (x++y).drop h=t) →
      Posting J E S x y i (q-headAt l+headAt r) j (.low π 0 π.goal) start z →
      S.resume J E x y start=(read.pass T (read.C.act l,z₀) t).2

structure VUniform (J : Dispatching F) (E : Ledger F)
    (read : ((J.press E A phi).agenda.queries L).Reader)
    (l t : Incidence.Program α M V D₀ b Aux g.d) (k q m : Nat)
    (name : VName p) (π : LowPlan p M V) (z₀ z : V) : Prop where
  target : π.target=some name
  announced : VAddress F l t k q m name
  correct : ∀ ⦃t'⦄, Segment L (l++t') →
    (t=t' ∨ Inward F (l++t) (l++t') q (preserve E)) →
    Tape.prospect s k t'=Tape.prospect s k t → VAddress F l t' k q m name →
    VOutcome J E read l t' k q π z₀ z


end Dossier
end
end GSH.Mixed.Cold

