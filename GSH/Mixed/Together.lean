module

public import GSH.Mixed.WarmPatch

@[expose] public section

/-!
Two residuals can use different counts and different starting
ages and still issue exactly the same command at their common
arrival. The order width is compared there, not at installation.
-/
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


variable {z₁ : Mandate p M V}

structure Together (z₀ z₁ : Mandate p M V) : Prop where
  same : z₀.mode=z₁.mode
  general : z₀.aim.general=z₁.aim.general
  history : z₀.history=z₁.history
  order : z₀.installation=z₁.installation

namespace Together
variable (h : Together z₀ z₁)
include h

omit h in
theorem refl (z : Mandate p M V) : Together z z := ⟨rfl,rfl,rfl,rfl⟩

theorem plans : z₀.order=z₁.order := by rw [Mandate.order,h.order];rfl

theorem proposes (x : Int) (c : Pay.Owner (Content p M V)) :
    z₀.propose x c=z₁.propose x c := by
  cases c with
  | h => rfl
  | v => rw [Mandate.propose,Mandate.propose,h.order]

theorem command (x : Int) : z₀.command x=z₁.command x := by
  have e : z₀.admit x=z₁.admit x := by
    funext child
    have same : z₀.allowed x child ↔ z₁.allowed x child := by
      simp only [Mandate.allowed,h.proposes,h.history]
    by_cases q : z₁.allowed x child
    · simp [Mandate.admit,q,same.mpr q]
    · have no : ¬z₀.allowed x child := fun a => q (same.mp a)
      simp [Mandate.admit,q,no]
  have k : z₀.next x=z₁.next x := by
    funext child
    simp only [Mandate.next,h.history,h.proposes]
  simp only [Mandate.command,h.same,h.plans,e,k]

theorem next (x : Int) (c : Option (Pay.Owner (Content p M V))) :
    z₀.next x c=z₁.next x c := by simp only [Mandate.next,h.history,h.proposes]

theorem acting (F : Almanac T R s C L (Record D₀ M V b Aux)) :
    z₀.entered F w x y=z₁.entered F w x y := by
  simp only [Mandate.entered,h.general,h.history]

end Together


namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem compatible (plan : Together z₀ z₁)
    (cash : S.aperture F (x++t) (x.length+j) z₀=S₁.aperture F t j z₁) :
    (S.advance F (x++t) (x.length+j) z₀).start=(S₁.advance F t j z₁).start ∧
    (S.advance F (x++t) (x.length+j) z₀).cache=(S₁.advance F t j z₁).cache := by
  have place₀ : S.place (x++t) (x.length+j)=S₁.place t j := by rw [place,place,h.pos]
  have ins : S.install F (x++t) (x.length+j) z₀=S₁.install F t j z₁ := by
    rw [install,install,cash,place₀,plan.command]
  simp only [advance,cash,ins,place₀,plan.next,and_self]

theorem text : erase S₁.past=erase S.past++x := by
  have e := h.pair.text
  simp only [script,attach,erase_add,returns,←List.append_assoc] at e
  exact (List.append_cancel_right e).symm

theorem past_eq (j : Nat) (z₀ z₁ : Mandate p M V) :
    erase (S.advance F (x++t) (x.length+j) z₀).past=
    erase (S₁.advance F t j z₁).past := by
  rw [advance_erase,advance_erase,h.text,List.take_append,
    List.take_of_length_le (Nat.le_add_right x.length j),Nat.add_sub_cancel_left,List.append_assoc]

theorem entered (plan : Together z₀ z₁) (after : 0<headAt (t.take j))
    (far : z₁.aim.general → F.scope p.hist S.past x (t.take j) (t.drop j)) :
    ∃ u, (S.advance F (x++t) (x.length+j) z₀).past=attach S.past x++u ∧
      (S₁.advance F t j z₁).past=S₁.past++u ∧ erase u=t.take j := by
  have k : ∃ u, z₀.entered F S.past ((x++t).take (x.length+j)) ((x++t).drop (x.length+j))=
      attach S.past x++u ∧ z₁.entered F S₁.past (t.take j) (t.drop j)=S₁.past++u := by
    rw [plan.acting,List.take_append,List.take_of_length_le (Nat.le_add_right x.length j),
      Nat.add_sub_cancel_left,←List.drop_drop,List.drop_left]
    unfold Mandate.entered
    split
    · next g => exact Almanac.restore_shift h.text h.cut (far g) after _
    exact ⟨Journal.plain _,by simp [attach],rfl⟩
  obtain ⟨u,a,b⟩ := k
  refine ⟨u,a,b,?_⟩
  have e := congrArg erase b
  rw [Mandate.entered_erase,erase_add] at e
  exact (List.append_cancel_left e).symm

end Passage

end Dossier
end
end GSH.Mixed.Cold

