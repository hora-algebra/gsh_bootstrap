module

public import GSH.Mixed.Geom.Meet

@[expose] public section

/-! The end tests needed for a high comparison. One sufficiently
late payment suffices under equal stop offsets. Without equal stop
offsets, use the two independent guarantees of room. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


theorem Short.before_stop (h : Short F t i k n)
    (far : (F.line t).clock s.δ i+(n+2)*s.δ≤(F.line t).clock s.δ q) :
    i+k+1<F.stop t := by
  have v : min q (F.line t).bound≤F.stop t := Nat.min_le_right _ _
  rw [frozen (F.line t) q] at far
  have := F.space.facts
  have := (F.line t).at_most s.δ (Nat.le_add_right (i+k) 1)
  rw [Nat.add_mul] at far
  apply Nat.lt_of_not_ge
  intro e
  have := (F.line t).ordered s.δ (Nat.le_trans v e)
  unfold Short at *
  omega

namespace Meet
variable (h : Meet F t u i j)
include h

theorem symmetric : Meet F u t j i := by
  obtain ⟨a,b,k,gap,m⟩ := h
  exact ⟨b,a,k,gap.symm,fun p q => (m q p).symm⟩

theorem late (far : (F.line t).clock s.δ i+104*s.δ≤(F.line t).clock s.δ q)
    (eq : F.stop t+j=F.stop u+i) :
    ∃ k, Pair F t u i j k 102 ∧ Late F t u (i+k) (j+k) := by
  obtain ⟨a,b,k,gap,m⟩ := h
  have := gap.1.before_stop far
  have := F.within u b.1
  exact ⟨k,gap,m (gap.1.before far a.1) (by omega)⟩

theorem both (far : (F.line t).clock s.δ i+104*s.δ≤(F.line t).clock s.δ q)
    (far' : (F.line u).clock s.δ j+104*s.δ≤(F.line u).clock s.δ p) :
    ∃ k, Pair F t u i j k 102 ∧ Late F t u (i+k) (j+k) := by
  obtain ⟨a,b,k,gap,m⟩ := h
  exact ⟨k,gap,m (gap.1.before far a.1) (gap.2.before far' b.1)⟩

theorem after (far : (F.line t).clock s.δ i+1000*s.δ≤(F.line t).clock s.δ q)
    (same : Boundary.Suffix F t u i j) :
    ∃ k, (F.line t).clock s.δ (i+k)≤(F.line t).clock s.δ i+1000*s.δ ∧
      Late F t u (i+k) (j+k) := by
  obtain ⟨k,⟨price,_⟩,hit⟩ := h.late (q:=q) (by omega) same.shield.stop
  unfold Short at price
  exact ⟨k,by omega,hit⟩

end Meet
end
end GSH.Joining
