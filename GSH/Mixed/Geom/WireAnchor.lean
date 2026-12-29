module

public import GSH.Mixed.Geom.WirePair

@[expose] public section

/-! A restart may be based after the contact, for instance at the
output of its straddling hard. Its price, rather than its physical
distance, controls the available region. -/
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

variable {P : Type} {t₀ u₀ v₀ w₀ l₀ r₀ z₀ : Wire α M D P g.d}


structure Anchor (F : Almanac T R s C L D) (t₀ v₀ : Wire α M D P g.d)
    (l : Geom.Tape α M D g.d) (i a : Nat) : Prop where
  placed : ∃ l₀, t₀=l₀++v₀ ∧ WellFormed L l₀ ∧ headAt l₀=a
  history : History L l
  valid : WellFormed L v₀
  price : (F.line (Wire.bare t₀)).clock s.δ a≤(F.line (Wire.bare t₀)).clock s.δ i+98*s.δ

namespace Anchor
variable (h : Anchor F t₀ v₀ l i a)
include h

theorem origin : Earlier L t₀ v₀ l (max i a) (headAt l+(i-a)) := by
  obtain ⟨p,eq,ok,e⟩ := h.placed
  exact ⟨⟨p,eq,ok,by omega,by omega⟩,h.history,h.valid⟩

theorem after (view : Viewport F (Wire.bare t₀) w i k m n) (size : 98≤m) : a<i+k := by
  have := Nat.mul_le_mul_right s.δ size
  have := view.wide
  have := h.price
  apply Nat.lt_of_not_ge
  intro low
  have := (F.line (Wire.bare t₀)).ordered s.δ low
  omega

theorem move (view : Viewport F (Wire.bare t₀) w i k m n) (size : 98≤m) :
    Viewport F (Wire.bare t₀) w (max i a) (i+k-max i a) 0 n := by
  have e : max i a+(i+k-max i a)=i+k := by have := h.after view size;omega
  obtain ⟨r,eq,wf,len⟩ := view.left
  refine ⟨⟨r,eq,wf,len.trans e.symm⟩,view.right,?_,?_⟩
  · unfold Short
    rw [e]
    have := (F.line (Wire.bare t₀)).ordered s.δ (Nat.le_max_left i a)
    have low := view.early
    unfold Short at low
    omega
  rw [e]
  have := Nat.mul_le_mul_right s.δ size
  have := view.wide
  have := h.price
  rcases Nat.le_total i a with b|b
  · rw [Nat.max_eq_right b];omega
  rw [Nat.max_eq_left b];omega


theorem advance (fin : F.Final)
    (text : t₀=r₀++w₀) (wf : WellFormed L r₀) (eq : headAt r₀=i+k)
    (valid : WellFormed L w₀) (view : Viewport F (Wire.bare t₀) (Wire.bare w₀) i k m n)
    (lo : 98≤m) (cap : n≤445)
    (far : (F.line (openedTape l v₀)).clock s.δ (headAt l+(i-a))+449*s.δ≤
      (F.line (openedTape l v₀)).clock s.δ q) :
    Advance F v₀ w₀ l (headAt l+(i-a)) (i+k-max i a) := by
  have shifted := h.move view lo
  have later := h.after view lo
  have lt := (shifted.long fin cap h.origin.revise far).short
  exact h.origin.advance fin text wf (by omega) valid shifted cap
    (lt.before far h.origin.segment.1)

theorem adjusted (view : Viewport F (Wire.bare t₀) w i k m n) (size : 98≤m) :
    headAt l+(i-a)+(i+k-max i a)+a=headAt l+i+k := by
  have := h.after view size
  omega

end Anchor
end
end GSH.Joining
