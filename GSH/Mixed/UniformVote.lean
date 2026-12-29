module

public import GSH.Mixed.Unison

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

namespace Unison
variable (h : Unison E S S₁ t)
include h

theorem concord (J : Dispatching F) :
    Booklet.Concord U (S.sample J E t) (S₁.sample J E t) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,fun i => h.beat (i-1),?_⟩
  · rintro (_|i)
    · exact h.zero.present
    exact (h.signal i).present
  · rintro (_|i)
    · exact h.zero.slot
    exact (h.signal i).slot
  · rintro (_|i)
    · rfl
    exact congrArg Nat.succ (h.last i)
  · rintro (_|i)
    · exact h.zero.weak
    exact (h.signal i).weak
  · rintro (_|i)
    · exact h.zero.life
    exact (h.signal i).life
  rintro i (_|j) a b l
  · omega
  exact h.sign J a b

theorem aged (i j : Nat) :
    block (F.changed (S.script t)) (S.position t i)+block (F.changed (S₁.script t)) (S₁.position t j)=
    block (F.changed (S₁.script t)) (S₁.position t i)+block (F.changed (S.script t)) (S.position t j) := by
  unfold position point
  have := h.actual.offset (gap t i)
  have := h.actual.offset (gap t j)
  unfold first at *
  omega

theorem ready :
    Shots.ready F S.past m t i j d₀ ↔ Shots.ready F S₁.past m t i j d₀ := by
  have e := h.aged (i-1) j
  simp only [Shots.ready]
  simp only [script,position] at e
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  omega

theorem license (J : Dispatching F) (a : ((S.sample J E t).notice (i+1)).present) :
    E.permittedStart S.start.past S.first (S.script t) S.first (S.position t i) ↔
    E.permittedStart S₁.start.past S₁.first (S₁.script t) S₁.first (S₁.position t i) := by
  have b : (E.signal S.past t i).present := a
  by_cases y : FirstGap t i
  · rw [Ledger.signal,ite_eq_left y] at b
    rw [h.same]
    exact h.actual.licensed (i:=gap t i) b _
  rw [Ledger.signal,ite_eq_right y] at b
  exact False.elim b

end Unison

end Dossier
end
end GSH.Mixed.Cold

