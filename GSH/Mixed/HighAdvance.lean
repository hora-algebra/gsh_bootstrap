module

public import GSH.Mixed.FreePayment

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

variable {action : HAction p M V}

def highAdvance (S : RegisterState α M V D₀ b Aux g.d)
    (F : Almanac T R s C L (Record D₀ M V b Aux)) (h : HAction p M V)
    (count rank : Nat) (x t : Incidence.Program α M V D₀ b Aux g.d) :=
  S.advance F (x++t) x.length (.high h (.general count rank))

theorem highAdvance_past :
    (S.highAdvance F action i j x t).past = F.rebuild S.past action.history.recent x t := by
  simp only [highAdvance,advance,Mandate.entered,List.take_left,List.drop_left]
  rfl

theorem highAdvance_text :
    erase (S.highAdvance F action i j x t).past=erase S.past++x := by
  rw [highAdvance_past,F.erase_rebuild]

theorem highAdvance_start (skip : action.post.install=false) :
    (S.highAdvance F action i j x t).start=⟨action.history,none⟩ := by
  simp only [highAdvance,advance,install,Pay.Receipt.install,Mandate.next,Mandate.command,
    Mandate.order,Mandate.installation,skip,Mandate.mode,Pay.Mode.permit]
  rfl

end Dossier
end
end GSH.Mixed.Cold

