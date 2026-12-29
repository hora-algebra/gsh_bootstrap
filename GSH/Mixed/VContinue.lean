module

public import GSH.Mixed.VTerm

@[expose] public section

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


namespace OrdinalSpan
variable (h : OrdinalSpan P δ g a q e)
include h


theorem ordinary (tr : mand.aim.Moves P δ a z)
    (lt : q<z) (room : Reserved P δ p.L.k q z e)
    (safe : safeGeneral p.L.k mand.aim.target) :
    Payable mand e ∧ (reduced e mand).aim.Moves P δ q z := by
  have points := h.count tr.2.2.1 lt room
  obtain ⟨ord,gen⟩ := h.reserve tr.2.2.1 lt room safe
  have left (π : LowPlan p M V) u goal (eq : mand=.low π u goal) :
      u+e<p.L.d ∧ P.Fewer q (p.L.d-(u+e)) z := by
    subst mand
    exact h.fewer (tr.2.2.2 _ rfl) lt (Nat.le_of_lt tr.site.1)
  refine ⟨⟨ord,gen,fun x u k eq => (left x u k eq).1⟩,lt,h.point,?_,?_⟩
  · cases mand <;> exact points
  cases mand with
  | high => exact Aim.left_none rfl
  | low π u goal =>
    exact (Aim.left_some rfl).mpr (left _ _ _ rfl).2

theorem final (tr : mand.aim.Closes P a) (alive : Alive P a) :
    Payable mand e ∧ (reduced e mand).aim.Closes P q := by
  have left (π : LowPlan p M V) u goal (eq : mand=.low π u goal) :
      u+e<p.L.d ∧ P.Fewer q (p.L.d-(u+e)) P.bound := by
    subst mand
    exact h.fewer (tr.2 alive _ rfl) h.point.1 (Nat.le_refl _)

  have eq : mand.aim.target=.terminal := tr.1
  refine ⟨⟨?_,?_,fun x u k eq => (left x u k eq).1⟩,?_,?_⟩
  · rw [eq];intro n bad;contradiction
  · rw [eq];intro n r bad;contradiction
  · cases mand with
    | high a k => change k=.terminal at eq;rw [eq];rfl
    | low c u k => change k=.terminal at eq;rw [eq];rfl
  intro _
  cases mand with
  | high => exact Aim.left_none rfl
  | low π u k => exact (Aim.left_some rfl).mpr (left _ _ _ rfl).2

end OrdinalSpan

end Dossier
end
end GSH.Mixed.Cold

