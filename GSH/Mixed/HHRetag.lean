module

public import GSH.Mixed.HHReplace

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


theorem inserted (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) (order : i≤j) :
    t.take i++(t.take j).drop i=t.take j := by
  conv => lhs;lhs;rw [←Nat.min_eq_left order,←List.take_take]
  rw [List.take_append_drop]

theorem split_script (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) (order : i≤j) :
    attach (attach S.past (t.take i)) ((t.take j).drop i++t.drop j)=S.script t := by
  rw [attach_again,←List.append_assoc,inserted t i j order,List.take_append_drop]
  rfl

theorem retag (cut : FirstGap t i)
    (lt : S.position t i<S.position t j)
    (far : S.position t i=S.first ∨
      (F.line (erase (S.script t))).chart.step (S.position t i) p.hist < S.position t j)
    (d : Mandate p M V) :
    (S.advance F t j d).script (t.drop j)=
      attach (d.entered F (attach S.past (t.take i)) ((t.take j).drop i) (t.drop j)) (t.drop j) := by
  have le : i≤j := Nat.le_of_not_gt fun h => Nat.not_le_of_gt lt
    (Journal.point_order _ _ (Nat.le_of_lt h))
  have part := inserted t i j le
  have limit : F.scope p.hist S.past (t.take i) ((t.take j).drop i) (t.drop j) := by
    rcases far with pos|end₀
    · left
      have l : index t (gap t i)=i := cut.eq
      simp only [position,point,first,Nat.add_eq_left] at pos
      rw [pos,index_zero] at l
      rw [←l,List.take_zero]
    right
    rw [List.append_assoc (erase S.past),part,List.append_assoc,List.take_append_drop]
    simp only [script,position,point,attach,erase_add,returns] at end₀
    exact end₀
  have after : 0<headAt ((t.take j).drop i) := by
    have u := congrArg headAt part
    rw [head_advance] at u
    simp only [position,point,gap] at lt
    omega
  dsimp only [advance,script]
  congr 1
  conv => lhs;rw [←part]
  unfold Mandate.entered
  split
  · have text : erase (attach S.past (t.take i))=erase S.past++t.take i := by
      simp [attach]
    obtain ⟨_,a,b⟩ := Almanac.restore_shift text cut.2 limit after d.history.recent
    exact a.trans b.symm
  exact (attach_again ..).symm


end Dossier
end
end GSH.Mixed.Cold

