module

public import GSH.Mixed.Value

@[expose] public section

/-!
Equivalent histories give identical numerical results on the
entire remaining segment. It suffices to compare the first unpaid
part or the next actual appointment.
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


namespace Equivalent
variable (h : Equivalent E S S₁ t)
include h


theorem quiet (q : Nat) : S.Quiet J E t q ↔ S₁.Quiet J E t q :=
  ⟨fun a _ _ _ d => a (h.grants.mpr d),fun a _ _ _ d => a (h.grants.mp d)⟩

theorem paid : S.Due J E t i j d₀ ↔ S₁.Due J E t i j d₀ :=
  and_congr h.grants (h.quiet _)

theorem value (J : Dispatching F) (y : V) :
    S.value J E t y=S₁.value J E t y := by
  induction len : t.length using Nat.strongRecOn generalizing S S₁ t y with
  | ind n ih =>
    cases inv : S₁.invoice J E t with
    | none =>
      have a := uncovered inv
      have z : J.balance S.past t=J.balance S₁.past t := h.finalCharge J
      rw [free_value ((h.quiet _).mpr a),free_value a,z]
    | some d =>
      obtain ⟨j,b⟩ := d
      obtain ⟨i,a⟩ := invoice_ok inv
      rw [a.value, (h.paid.mpr a).value]
      split
      · rfl
      next no =>
        exact ih (t.drop j).length (by have := a.1.positive;rw [List.length_drop];omega)
          (h.resume a.1 no) _ rfl

end Equivalent

end Dossier
end
end GSH.Mixed.Cold

