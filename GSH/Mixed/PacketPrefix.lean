module

public import GSH.Mixed.PacketNames

@[expose] public section

/-!
Unilateral name and cap tests. Facts at y do not require
the closing status or an actual count to the future terminal.
-/
set_option autoImplicit false
namespace GSH.Pay.Goal
open GSH.Recall
variable {A B : Line} {δ s x y : Nat} {closing later : Prop}
  {L : Limits} {request : Goal}

theorem exposed (past : A.Exposed B x) (now : A.site x) (early : y ≤ x) (start : s ≤ x) :
    request.points A δ s closing y ↔ request.points B δ s later y := by
  have l := past.live
  have r := past.other
  cases request with
  | orbit n =>
    simp only [points,past.same _ start,past.orbit_hit early]
    exact and_congr_left fun _ => by omega
  | general n k =>
    simp only [points,past.same _ start,past.names now early]
  | terminal =>
    simp only [points]
    exact ⟨fun h => False.elim (by have := h.1; omega),
      fun h => False.elim (by have := h.1; omega)⟩

theorem vExposed (past : A.Exposed B x) (now : A.site x) (early : y ≤ x) (start : s ≤ x) :
    request.VTarget A L δ s closing y ↔ request.VTarget B L δ s later y :=
  and_congr (exposed past now early start) (past.cap early)

end GSH.Pay.Goal

namespace GSH.Mixed.PacketSpec
open GSH.Pay GSH.Recall
variable {p : Param} {A B : Line} {δ i s x q : Nat}
  {choice : HName p} {l r : Rank p → HName p}

theorem HName.exposed (past : A.Exposed B x) (now : A.site x) (early : q ≤ x) (start : s ≤ x) :
    choice.applies A δ s q ↔ choice.applies B δ s q :=
  and_congr Iff.rfl (Goal.exposed past now early start)

theorem option_exposed (past : A.Exposed B x) (now : A.site x)
    (seen : A.Visible δ i s) (start : s≤x) (early : q≤x)
    (single : l (key p A δ i s)=r (key p A δ i s)) :
    (l (key p A δ i s)).applies A δ s q ↔ (r (key p B δ i s)).applies B δ s q := by
  have eq : key p A δ i s=key p B δ i s :=
    congrArg (code p) (past.slot now (Nat.le_trans seen.after start) start)
  rw [single,←eq,HName.exposed past now early start]

end GSH.Mixed.PacketSpec
