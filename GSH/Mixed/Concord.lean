module

public import GSH.Mixed.Review

@[expose] public section

/-!
The old owner has no incoming column that needs to be transported.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}

structure Concord (T : Beacon.Tables p) (B C : Booklet p K Y V) : Prop where
  size : B.size=C.size
  present : ∀ i, (B.notice i).present ↔ (C.notice i).present
  role : ∀ i, (B.notice i).isSlot ↔ (C.notice i).isSlot
  last : ∀ i, (B.notice i).last=(C.notice i).last
  weak : ∀ i, (B.notice i).weak ↔ (C.notice i).weak
  life : ∀ i, (B.notice i).life=(C.notice i).life
  beat : ∀ i, B.clock i+C.clock 0=C.clock i+B.clock 0
  signs : ∀ i j, (B.notice i).present → (B.notice j).present → i<j →
    (B.sign T i j ↔ C.sign T i j)

structure Alike (B C : Booklet p K Y V) (i : Nat) : Prop where
  pos : (B.request i).pos=(C.request i).pos
  gen : (B.request i).general=(C.request i).general
  term : (B.request i).terminal=(C.request i).terminal

namespace Concord
variable (h : Concord T B C)
include h

theorem front (i : Nat) : B.kind i=C.kind i := by simp only [kind,h.role]

theorem late (i j n : Nat) : B.clock i≤B.clock j+n ↔ C.clock i≤C.clock j+n := by
  have := h.beat i
  have := h.beat j
  omega

theorem early (i j n : Nat) : B.clock i+n≤B.clock j ↔ C.clock i+n≤C.clock j := by
  have := h.beat i
  have := h.beat j
  omega

theorem equal (i j : Nat) : B.clock i=B.clock j ↔ C.clock i=C.clock j := by
  have := h.beat i
  have := h.beat j
  omega

theorem expiry (i j : Nat) : B.expires i j ↔ C.expires i j := by
  simp only [expires,←Nat.not_le,h.late,h.life,h.last]

theorem timing (g : Alike B C i) :
    (B.episode A T).Timely i ↔ (C.episode A T).Timely i := by
  rw [B.precise,C.precise,g.pos,h.last,h.size,h.front,g.term,h.early,h.late]

theorem ready (g : Alike B C i) :
    (B.episode A T).Qualified i ↔ (C.episode A T).Qualified i := by
  rw [Episode.Qualified,Episode.Qualified,h.timing g]
  change (_ ∧ (B.kind _=_ → (B.request _).terminal=_ → (B.notice _).weak)) ↔ _
  rw [g.term,h.front,h.weak];rfl

end Concord
end
end GSH.Mixed.Hot.Booklet
