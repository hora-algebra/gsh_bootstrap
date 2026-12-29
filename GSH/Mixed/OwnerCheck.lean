module

public import GSH.Mixed.Installed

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



def ValidV (U : Beacon.Tables p) (S : RegisterState α M V D₀ b Aux g.d)
    (age : Age p) (letter : RightPacket p M V) (price : M → V) :=
  p.L.R≤age.val ∧
  ∃ place life goal,
    S.table age.val=some (Register.emit Content.target (.inl (place,letter))) ∧
    letter.plan.goal.adjust p.L age.val=some goal ∧
    designated S.start.past=some (⟨letter.forecast,place.shift ((S.first:Int)%U.total)⟩,life) ∧
    (Parent p age letter price).duration≤life

theorem checked_V (a : (S.advance F t j z₀).start.owner=some (Parent p age letter price)) :
    ValidV U (S.advance F t j z₀) age letter price := by
  change (z₀.next _ (S.install F t j z₀)).owner=_ at a
  cases k : (S.install F t j z₀) with
  | none => rw [k] at a;contradiction
  | some child =>
    rw [k] at a
    obtain ⟨r,place,life,goal,b,c,d,e,f⟩ := installed_V k a
    refine ⟨r,place,life,goal,?_,d,by rw [advance_first];exact e,f⟩
    rw [installed_table,k,c,carry,Pay.Tape.cut,ite_eq_left (Nat.lt_succ_self _)]
    exact b

theorem Arrived.valid_V (h : Arrived J E S t)
    (a : S.start.owner=some (Parent p age letter price)) :
    ValidV U S age letter price := by
  cases h with
  | start => contradiction
  | paid => exact checked_V a

theorem installed_H (k : (z₀.command hit).install p.L bank=some child)
    (a : (z₀.next hit (some child)).owner=some (.inl explicit)) :
    ∃ life, child=.h (Register.emit Content.target (.inr explicit)) ∧
      designated z₀.history=some (explicit.row,life) ∧
      Residual.duration (.inl explicit)≤life ∧ explicit.row.isH := by
  obtain ⟨z,row,life,u,m,c,x⟩ := Mandate.installed_data k
  obtain rfl := Option.some.inj (m.symm.trans a)
  cases child with
  | h y =>
    rcases y with ⟨target,raw⟩
    simp only [Mandate.propose] at u
    split at u
    · contradiction
    split at u
    · next yes =>
      cases u
      obtain ⟨b,rfl⟩ := yes
      exact ⟨_,rfl,c,x,b⟩
    contradiction
  | v x age₀ goal =>
    simp only [Mandate.propose] at u
    split at u
    · split at u <;> cases u
    contradiction


end Dossier
end
end GSH.Mixed.Cold

