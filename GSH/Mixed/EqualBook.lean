module

public import GSH.Mixed.Concord

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}

namespace Concord
variable (h : Concord T B C)
include h

theorem past (a : (B.notice i).present) (b : (B.notice j).present) :
    B.PastRefusal A T i j ↔ C.PastRefusal A T i j := by
  unfold PastRefusal
  rw [←h.last]
  apply and_congr_right
  intro early
  have lt := Nat.lt_of_le_of_lt (B.forward _) early
  simp only [Hidden,h.front,h.late,h.last,h.expiry,h.signs _ _ b a lt]

theorem weak_refusal (i j : Nat) :
    B.WeakRefusal A i j ↔ C.WeakRefusal A i j := by
  simp only [WeakRefusal,WeakNear,h.weak,h.front,h.late,h.last]

theorem future (g : Alike B C i)
    (a : (B.notice i).present) (b : (B.notice j).present) :
    B.FutureRefusal A T i j ↔ C.FutureRefusal A T i j := by
  unfold FutureRefusal
  rw [←h.last]
  apply and_congr_right
  intro early
  have lt := Nat.lt_of_le_of_lt (B.forward _) early
  simp only [Hidden,exempt,h.front,h.last,h.late,h.equal,h.expiry,g.pos,g.term,g.gen,
    h.signs _ _ a b lt]

theorem challenge (g : Alike B C i) (a : (B.notice i).present) (j : Nat) :
    (B.episode A T).Challenge i j ↔ (C.episode A T).Challenge i j := by
  rw [B.challenge A T a,C.challenge A T ((h.present i).mp a),Reject,Reject,←h.present]
  apply and_congr_right
  intro b
  rw [h.past a b,h.weak_refusal,h.future g a b]

theorem checks (g : Alike B C i) (a : (B.notice i).present) :
    (B.episode A T).Wins i ↔ (C.episode A T).Wins i := by
  rw [Episode.outcome,Episode.outcome,h.ready g]
  simp only [h.challenge g a]

end Concord
end
end GSH.Mixed.Hot.Booklet
