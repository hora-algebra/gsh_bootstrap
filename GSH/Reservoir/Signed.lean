module

public import GSH.Reservoir.Forms

@[expose] public section

/-! The bias bounds both signed arms through the omitted tuple. -/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}

namespace Form.Range
variable (h : f.Range s)
include h

theorem exportValue (lo : -2≤f.bias) (up : f.bias≤97) :
    Signed s.order (f.enc s) := by
  have p := Int.le_of_lt s.pp
  obtain ⟨a,b⟩ := h.passive
  have r := Int.mul_le_mul_of_nonneg_left up p
  have l := Int.mul_le_mul_of_nonneg_left lo p
  rw [Int.mul_comm s.P 97] at r
  rw [Int.mul_comm s.P (-2),Int.neg_mul,Int.mul_comm 2] at l
  have hp := s.pp
  have k : f.high s+2≤s.cap ∧ -s.cap≤f.high s-2 := by
    unfold Form.high Sizes.cap
    rw [Int.mul_comm s.P 100]
    omega
  have u := Int.mul_le_mul_of_nonneg_left k.1 (Int.le_of_lt s.bp)
  have v := Int.mul_le_mul_of_nonneg_left k.2 (Int.le_of_lt s.bp)
  rw [Int.mul_add,Int.mul_comm s.B 2] at u
  rw [Int.mul_neg,Int.mul_sub,Int.mul_comm s.B 2] at v
  have := s.bp
  have := h.low
  unfold Signed Sizes.order enc
  omega

theorem left (e : f.bias=2) :
    1≤f.enc s ∧ f.enc s<s.order := by
  have d := h.exportValue (by omega) (by omega)
  have a : 2≤f.high s := by
    have := h.passive
    unfold Signed at this
    have := s.pp
    unfold Form.high
    rw [e,Int.mul_comm s.P 2];omega
  have v := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt s.bp)
  rw [Int.mul_comm s.B 2] at v
  have := h.low
  have := s.bp
  exact ⟨by unfold enc;omega,d.2⟩

theorem right (e : Digit 100 (2+f.bias)) :
    Signed s.order (f.enc s) := by
  unfold Digit at e
  exact h.exportValue (by omega) (by omega)

end Form.Range
end GSH.Reservoir

