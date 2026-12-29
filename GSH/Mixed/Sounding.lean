module

public import GSH.Mixed.UniformVote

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

structure Sounding (J : Dispatching F) (E : Ledger F)
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop extends Unison E S S₁ t where
  calls : ∀ i j, i≤j → J.all (S.script t) (S.position t i) (S.position t j) =
    J.all (S₁.script t) (S₁.position t i) (S₁.position t j)
  moves : ∀ i j (o : Ticket p M V), F.Travel S.past t i j o ↔ F.Travel S₁.past t i j o

namespace Sounding
variable (h : Sounding J E S S₁ t)
include h

theorem chooses (a : ((S.sample J E t).notice i).present) (j : Nat) (o : Ticket p M V) :
    (J.pages E S.past S.start).draw t i j=some o ↔
    (J.pages E S₁.past S₁.start).draw t i j=some o := by
  cases i with
  | zero => rw [Dispatching.ordered_base,Dispatching.ordered_base,h.same]
  | succ i =>
    rw [Dispatching.ordered_slot,Dispatching.ordered_slot]
    apply and_congr (h.license J a)
    by_cases l : i≤j
    · have e := h.calls i j l
      unfold script position at e
      rw [e]
    simp [l]

theorem applied (a : ((S.sample J E t).notice i).present) :
    J.applyFor E S.past S.start t i j d₀ ↔ J.applyFor E S₁.past S₁.start t i j d₀ := by
  simp only [Dispatching.applyFor,Shots.Submitted,h.chooses a,h.moves]

theorem agrees (a : ((S.sample J E t).notice i).present)
    (pay : J.applyFor E S.past S.start t i j d₀) :
    (S.sample J E t).Alike (S₁.sample J E t) i := by
  have k := (h.applied a).mp pay
  constructor <;> rw [sample,sample,Dispatching.charge pay,Dispatching.charge k] <;> rfl

theorem prospect :
    S.Prospective J E t i j d₀ ↔ S₁.Prospective J E t i j d₀ := by
  have u := h.concord J
  constructor
  · rintro ⟨e,a,b,c⟩
    exact ⟨(h.applied a).mp e,(u.present i).mp a,
      (u.checks (h.agrees a e) a).mp b,h.ready.mp c⟩
  rintro ⟨e,a,b,c⟩
  have z := (u.present i).mpr a
  have k := (h.applied z).mpr e
  exact ⟨k,z,(u.checks (h.agrees z k) z).mpr b,h.ready.mpr c⟩

end Sounding

end Dossier
end
end GSH.Mixed.Cold

