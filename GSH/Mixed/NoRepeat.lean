module

public import GSH.Mixed.OwnerCheck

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}



def low : Mandate p M V → Prop
  | .low .. => True
  | .high .. => False

theorem grant_H (k : (z₀.command hit).install p.L bank=some child)
    (a : (z₀.next hit (some child)).owner=some (.inl explicit)) :
    low z₀ ∧ explicit.target.goal.explicitOK p.L := by
  obtain ⟨_,rfl,_⟩ := installed_H k a
  obtain ⟨allow,ok,_⟩ := Mandate.installed k
  cases e : z₀.order with
  | skip => rw [e] at ok;contradiction
  | issueH r =>
    rw [e] at ok allow
    simp only [Pay.Order.prepare] at ok
    split at ok
    · next yes =>
      cases ok
      refine ⟨?_,yes⟩
      cases z₀ with
      | high a g => cases g <;> contradiction
      | low => trivial
    contradiction
  | recallV m =>
    rw [e,Pay.Order.prepare] at ok
    cases k : Pay.Tape.lookup p.L bank m with
    | none => simp [k] at ok
    | some a =>
      cases h : a.target.adjust p.L m <;> simp [k,h] at ok

theorem no_follow (a : (S.advance F t j z₀).start.owner=some (.inl explicit)) :
    low z₀ ∧ explicit.target.goal.explicitOK p.L := by
  change (z₀.next _ (S.install F t j z₀)).owner=_ at a
  cases k : S.install F t j z₀ with
  | none => rw [k] at a;contradiction
  | some x => rw [k] at a;exact grant_H k a

theorem Arrived.valid_H (h : Arrived J E S t)
    (a : S.start.owner=some (.inl explicit)) :
    explicit.target.goal.explicitOK p.L ∧ explicit.row.isH ∧
    ∃ life, designated S.start.past=some (explicit.row,life) ∧
      Residual.duration (.inl explicit)≤life := by
  cases h with
  | start => contradiction
  | @paid S t i j d =>
    have yes := (no_follow a).2
    change (d.plan.next _ (S.install F t j d.plan)).owner=_ at a
    cases k : S.install F t j d.plan with
    | none => rw [k] at a;contradiction
    | some x =>
      rw [k] at a
      obtain ⟨l,_,r,m,n⟩ := installed_H k a
      exact ⟨yes,n,l,r,m⟩

end Dossier
end
end GSH.Mixed.Cold

