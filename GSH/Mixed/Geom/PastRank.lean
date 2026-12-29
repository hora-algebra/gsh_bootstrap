module

public import GSH.Mixed.Geom.Launch
public import GSH.Mixed.Core.SharedRanks

@[expose] public section

/-! The one-based rank of an arriving introduction is already
known from the past at its arrival. The prefix is allowed to end
before other zero-width operations at the very same coordinate. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Timeline
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A B : Timeline T R s C L D} {x c p q o θ r : Nat}
  {P : Tiling s} {z z' : Int}

namespace Arrival
variable (h : A.Arrival p c θ x) (later : x ≤ q)
  (now : A.line.site q) (past : A.line.Exposed B.line q)
include h later now past

omit now in
theorem offer_eq : A.offer c θ = B.offer c θ :=
  (past.pick _).eq (Nat.le_trans h.visible.after later)

theorem past_rank : A.ordinal c θ x = B.ordinal c θ x := by
  rw [ordinal,ordinal,←h.offer_eq later past]
  exact past.slot now (Nat.le_trans h.visible.after later) later

theorem paste : B.Arrival p c θ x := by
  have e := h.offer_eq later past
  refine ⟨by rw [←e]; exact h.later,?_,?_⟩
  · rw [←e]
    exact (past.visible now later).mp h.visible
  · unfold cost
    rw [←past.clock now later,←past.clock now (show p≤q by have := h.passed; omega)]
    exact h.short

omit later now past in
theorem same_past (common : Tape.SamePast A.text B.text x) (live : x < B.stop)
    (a : A.Tiled P z) (b : B.Tiled P z') :
    B.Arrival p c θ x ∧ A.ordinal c θ x=B.ordinal c θ x ∧ A.offer c θ=B.offer c θ := by
  have ex := exposed common h.visible.live live a b h.visible.valid
  exact ⟨h.paste (Nat.le_refl x) h.visible.valid ex,
    h.past_rank (Nat.le_refl x) h.visible.valid ex,h.offer_eq (Nat.le_refl x) ex⟩

end Arrival
end
end GSH.Mixed.Geom.Timeline
