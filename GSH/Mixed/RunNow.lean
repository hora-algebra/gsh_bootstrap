module

public import GSH.Mixed.Dossier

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


theorem immutable : Register.Faithful Content.target p.L S.table :=
  Register.writes _ _

theorem registered :
    Register.Faithful Content.target p.L (S.aperture F t j z₀) := by
  let A := Capsule.still (Symbol (α×Bool) M (Record D₀ M V b Aux) g.d)
  exact Register.reads Content.target (Register.writes _ _)
    (Mandate.immutable (F:=F) (w:=S.past) (t:=t) (i:=j) A z₀)

theorem installed_table :
    (S.advance F t j z₀).table=carry (S.aperture F t j z₀) (S.install F t j z₀) := by
  apply Register.recall
  cases S.install F t j z₀ with
  | none => exact Register.keep _ _ registered
  | some y => cases y with
    | h _ => exact registered
    | v _ _ _ => exact Register.keep _ _ registered

theorem applies (ok : S.admitted F t j z₀) :
    (z₀.notify F S.past A t j).run p.L S.table=some (S.outcome A F t j z₀) := by
  let c := z₀.publish A (A.read (S.advance F t j z₀).past) (S.place t j)
  change c.act p.L (S.span F t j) (S.aperture F t j z₀)=_
  rw [Pay.Receipt.act,ite_eq_left (show c.mode.ready p.L _ _ from ok)]
  unfold outcome
  by_cases k : z₀.mode=Pay.Mode.terminalV
  · rw [ite_eq_left k,ite_eq_left (show c.mode=Pay.Mode.terminalV from k)]
    rfl
  rw [ite_eq_right k,ite_eq_right (show c.mode≠Pay.Mode.terminalV from k)]
  rfl

theorem obtained (ok : (z₀.notify F S.past A t j).run p.L S.table=some r₀) :
    S.admitted F t j z₀ ∧ r₀=S.outcome A F t j z₀ :=
  ⟨Pay.Receipt.offered ok,Option.some.inj (ok.symm.trans (applies (Pay.Receipt.offered ok)))⟩

theorem restart_outcome (ok : z₀.mode≠Pay.Mode.terminalV) :
    restart p.L (S.outcome A F t j z₀)=(S.advance F t j z₀).written A := by
  rw [outcome,ite_eq_right ok]
  rfl

@[simp] theorem advance_erase :
    erase (S.advance F t j z₀).past=erase S.past++t.take j := Mandate.entered_erase ..

@[simp] theorem advance_first :
    (S.advance F t j z₀).first=S.position t j := by
  rw [first,←erase_head,advance_erase,head_advance,erase_head]
  rfl

theorem advance_full :
    erase ((S.advance F t j z₀).script (t.drop j))=erase (S.script t) := by
  simp only [script,attach,erase_add,returns,advance_erase,List.append_assoc,List.take_append_drop]

end Dossier
end
end GSH.Mixed.Cold

