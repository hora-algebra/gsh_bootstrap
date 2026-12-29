module

public import GSH.Mixed.VResent

@[expose] public section

/-! Continuing an in-flight ticket after a prescribed step count.
All numerical comparisons are on the unmodified donor line. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


namespace Dossier
open GSH.Pay (Goal)
variable {a e z u : Nat} {mand : Mandate p M V} {goal : Goal}
    {π : LowPlan p M V} {action : HAction p M V}


def subtract (e : Nat) : Goal → Goal
  | .terminal => .terminal
  | .orbit n => .orbit (n-e)
  | .general n r => .general (n-e) r

def reduced (e : Nat) : Mandate p M V → Mandate p M V
  | .high action goal => .high action (subtract e goal)
  | .low plan u goal => .low plan (u+e) (subtract e goal)

theorem reduced_valid (yes : mand.valid) : (reduced e mand).valid := by
  cases mand with
  | high a goal => cases goal <;> exact yes
  | low c k goal => exact trivial

theorem reduced_together (enough : ∀ u π n, mand=.low π u (.orbit n) → e≤n) :
    Together mand (reduced e mand) := by
  cases mand with
  | high a goal => cases goal <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | low π u goal =>
    refine ⟨?_,?_,rfl,rfl⟩
    · cases goal with
      | terminal | general => rfl
      | orbit n =>
        have := enough _ _ _ rfl
        change Pay.Mode.orbitV (u+n)=Pay.Mode.orbitV (u+e+(n-e))
        rw [Nat.add_assoc,Nat.add_sub_of_le this]
    cases goal <;> rfl

/-- At least one further payment visit or a genuine stop is expected. -/
structure OrdinalSpan (P : Line) (δ g a q e : Nat) : Prop where
  measured : P.Measured δ g
  elapsed : P.chart.step a e=q
  point : Alive P q

def Reserved (P : Line) (δ k q z e : Nat) :=
  e=0 ∨ P.clock δ q + 100*(k*δ) + 2000*δ < P.clock δ z

namespace OrdinalSpan
variable (h : OrdinalSpan P δ g a q e)
include h


theorem prev (eq : P.chart.step a n=z) (lt : q<z) :
    e<n ∧ P.chart.step q (n-e)=z := by
  have less : e<n := by
    apply Nat.lt_of_not_ge
    intro bad
    have := P.chart.order_time bad a
    rw [h.elapsed,eq] at this
    exact Nat.not_le_of_lt lt this
  exact ⟨less,by rw [←h.elapsed,←P.chart.step_add,Nat.add_sub_of_le (Nat.le_of_lt less),eq]⟩

theorem fewer (ok : P.Fewer a (d-u) z) (lt : q<z) (end' : z≤P.bound) :
    u+e<d ∧ P.Fewer q (d-(u+e)) z := by
  rw [P.fewer_iff end'] at ok ⊢
  have hi := h.prev rfl (Nat.lt_of_lt_of_le lt ok)
  rw [←hi.2] at ok
  exact ⟨by omega,by rwa [show d-(u+e)=d-u-e by omega]⟩

theorem count (ticket : Goal.points P δ a False z goal)
    (lt : q<z) (room : Reserved P δ k q z e) :
    Goal.points P δ q False z (subtract e goal) := by
  cases goal with
  | terminal => exact ticket.2.elim
  | orbit n => exact ⟨ticket.1,h.point.2,(h.prev ticket.2.2 lt).2⟩
  | general n r =>
    refine ⟨h.point.2,?_⟩
    rcases room with zero|space
    · have id := h.elapsed
      rw [zero] at id
      change a=q at id
      rw [←id,zero]
      exact ticket.2
    exact (h.measured.general_reserve ticket.2 h.elapsed space).2.2

theorem reserve (ticket : Goal.points P δ a False z goal)
    (lt : q<z) (room : Reserved P δ k q z e)
    (safe : safeGeneral k goal) :
    (∀ n, goal=.orbit n → e<n) ∧ safeGeneral k (subtract e goal) := by
  constructor
  · rintro n rfl
    exact (h.prev ticket.2.2 lt).1
  cases goal with
  | terminal | orbit => intro n r eq;contradiction
  | general n r =>
    intro m j eq
    obtain ⟨rfl,rfl⟩ := Goal.general.inj eq
    rcases room with zero|space
    · rw [zero,Nat.sub_zero]
      exact safe n r rfl
    exact (h.measured.general_reserve ticket.2 h.elapsed space).2.1


end OrdinalSpan

end Dossier
end
end GSH.Mixed.Cold

