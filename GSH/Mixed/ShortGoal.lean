module

public import GSH.Mixed.Late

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

variable {o : Ticket p M V}


def packed (m : Mandate p M V) :=
  ∀ a g, m=.high a g → ∃ y : HName p, g=y.goal

theorem old_packed (h : u.ticket=some o) : packed o.plan := by
  obtain ⟨z,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases z with
  | inl h' =>
    cases h;intro a g e
    cases e;exact ⟨_,rfl⟩
  | inr z =>
    obtain ⟨_,_,_⟩ := z
    obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp h
    intro a g e;contradiction

theorem fresh_packed (h : J.all w i j=some o) : packed o.plan := by
  rw [Dispatching.all] at h
  split at h
  · obtain ⟨_,_,_,_,h⟩ := Almanac.h_valid.mp h
    rw [highResult] at h
    split at h
    · cases h
      intro a g e
      cases e
      exact ⟨_,rfl⟩
    contradiction
  obtain ⟨a,c,e,rfl⟩ := Dispatching.low_valid h
  rw [J.low_own e] at h
  split at h
  · contradiction
  split at h
  · simp only [Almanac.askV,billV] at h
    split at h
    · cases h;intro a g e;contradiction
    contradiction

  rw [Almanac.askU] at h
  split at h
  · obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp m
    split at e
    · cases e
      intro a g z
      cases z
      exact ⟨_,rfl⟩
    contradiction
  contradiction

theorem Applied_packed (h : (J.pages E S.past S.start).draw t i j=some o) :
    packed o.plan := by
  cases i with
  | zero => exact old_packed (Dispatching.ordered_base.mp h).2
  | succ => exact fresh_packed (Dispatching.ordered_slot.mp h).2.2.2.2

theorem limit_low {P : Line} (u : Attend P j) (v : i<P.bound)
    (f : P.Fewer j k i) : block P i≤block P j+k := by
  have b := (P.fewer_iff (Nat.le_of_lt v)).mp f
  obtain ⟨l,r,e⟩ := u
  rw [block,block,Line.visit _ e l,Line.label_le]
  rw [show r+1+k=r+k+1 by omega]
  have y := P.chart.strict_time (Nat.lt_succ_self (r+k)) (P.pick 0)
  rw [P.chart.step_add _ r k,e,Nat.succ_eq_add_one] at y
  omega

end Dossier
end
end GSH.Mixed.Cold

