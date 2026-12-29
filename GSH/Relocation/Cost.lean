module

public import GSH.Relocation.Link
public import GSH.Mixed.Geom.ThroughPoint

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

namespace Link
variable (h : Link F t v u n m i i' fore aft)
include h

theorem front : n+fore*s.δ≤i := by
  have := (F.line t).at_most s.δ h.start
  have := h.room
  have := h.start
  omega

theorem long (low : k≤fore) : n+k*s.δ≤i :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _) h.front

theorem edge (lo : k≤fore) : m+k*s.δ≤i' := by
  have := h.pos
  have := h.long lo
  omega

theorem through (room : (F.line t).clock s.δ q+100*s.δ≤(F.line t).clock s.δ i+aft*s.δ) :
    Follow.ThroughPoint F t v q :=
  Follow.ThroughPoint.of_inward h.old h.past.old h.future room

theorem extend (limit : (F.line t).clock s.δ q≤(F.line t).clock s.δ i+aft*s.δ) :
    ∃ x, q<x ∧ SamePast t v x ∧ (F.line t).Exposed (F.line v) x ∧
      (F.line t).site x ∧ (F.line t).clock s.δ i+aft*s.δ<(F.line t).clock s.δ x := by
  obtain ⟨x,px,_,va,vb,sa,_,cost⟩ := h.future
  refine ⟨x,?_,px,Timeline.exposed (A:=F.actual t h.old) (B:=F.actual v h.past.old)
    (P:=F.P) (o:=F.o t) (o':=F.o v) px va vb rfl rfl sa,sa,cost⟩
  apply Nat.lt_of_not_ge
  intro no
  have := (F.line t).ordered s.δ no
  omega

theorem startCost : (F.line t).clock s.δ i=(F.line v).clock s.δ i := by
  obtain ⟨_,e,_,a,b,_⟩ := h.extend (q:=i) (Nat.le_add_right ..)
  exact a.clock b (Nat.le_of_lt e)

theorem costOf (lo : 2≤fore) (late : i≤q) (eq : q+m=q'+n)
    (limit : (F.line t).clock s.δ q≤(F.line t).clock s.δ i+aft*s.δ) :
    (F.line t).clock s.δ q+(F.line u).clock s.δ i'=
      (F.line u).clock s.δ q'+(F.line t).clock s.δ i := by
  obtain ⟨_,e,_,a,b,_⟩ := h.extend limit
  rw [a.clock b (Nat.le_of_lt e),h.startCost]
  exact h.past.cost h.pos eq (h.long lo) late

theorem live (lo : 2≤fore) (eq : q+m=q'+n) (late : i≤q)
    (limit : (F.line t).clock s.δ q≤(F.line t).clock s.δ i+aft*s.δ) :
    q<F.stop t ∧ q'<F.stop u ∧ (F.line t).site q=(F.line u).site q' := by
  obtain ⟨_,e,_,a,_,_⟩ := h.extend limit
  have z := h.long lo
  exact ⟨Nat.lt_trans e a.live,(h.past.live eq).mp (Nat.lt_trans e a.other),
    (a.same q (Nat.le_of_lt e)).trans (h.past.site eq (by omega))⟩

theorem roomAt (low : k+2≤fore) :
    (F.line u).clock s.δ m+k*s.δ≤(F.line u).clock s.δ i' := by
  obtain ⟨_,e,_,a,b,_⟩ := h.extend (q:=i) (Nat.le_add_right ..)
  have c := h.room
  rw [a.clock b (Nat.le_trans h.start (Nat.le_of_lt e)),h.startCost] at c
  have := h.past.discrepancy h.pos h.start
  have d := Nat.mul_le_mul_right s.δ low
  rw [Nat.add_mul] at d
  omega

end Link

end
end GSH.Relocation
