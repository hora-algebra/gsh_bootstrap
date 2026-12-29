module

public import GSH.Mixed.Sourced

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



theorem PreparedV {age₀ : Nat} {goal : Pay.Goal}
    (k : (z₀.command hit).install p.L bank=some (.v packet age₀ goal)) :
    p.L.R≤age₀ ∧ age₀<p.L.d ∧ bank age₀=some packet ∧
      packet.target.adjust p.L age₀=some goal := by
  have s := (Mandate.installed k).2.1
  cases e₀ : z₀.order with
  | skip => rw [e₀] at s;contradiction
  | issueH e =>
    rw [e₀] at s
    simp only [Pay.Order.prepare] at s;split at s <;> cases s
  | recallV a =>
    rw [e₀] at s
    obtain ⟨rfl,k,c⟩ := Pay.Order.acquired s
    obtain ⟨a,b,d⟩ := Pay.Tape.lookup_pos k
    exact ⟨a,b,d,c⟩

def Parent (p : Param) (age : Age p) (letter : RightPacket p M V)
    (price : M → V) : Residual p M V := .inr (age,letter,price)

theorem installed_V (k : (z₀.command hit).install p.L bank=some child)
    (a : (z₀.next hit (some child)).owner=some (Parent p age letter price)) :
    p.L.R≤age.val ∧
    ∃ place life goal,
      bank age.val=some (Register.emit Content.target (.inl (place,letter))) ∧
      child=.v (Register.emit Content.target (.inl (place,letter))) age.val goal ∧
      letter.plan.goal.adjust p.L age.val=some goal ∧
      designated z₀.history=some (⟨letter.forecast,place.shift hit⟩,life) ∧
      (Parent p age letter price).duration≤life := by
  obtain ⟨z,row,life,u,m,c,x⟩ := Mandate.installed_data k
  obtain rfl := Option.some.inj (m.symm.trans a)
  cases child with
  | h x =>
    simp only [Mandate.propose] at u
    split at u
    · contradiction
    split at u <;> cases u
  | v x age₀ goal =>
    obtain ⟨r,l,e,b⟩ := PreparedV k
    rcases x with ⟨target,raw⟩
    simp only [Mandate.propose] at u
    split at u
    · next cmd pos y c₀ c₁ =>
      split at u
      · next yes =>
        obtain ⟨rfl,_,rfl,w⟩ := yes
        cases u
        exact ⟨r,_,_,_,e,rfl,w,c,x⟩
      contradiction
    contradiction

end Dossier
end
end GSH.Mixed.Cold

