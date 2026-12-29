module

public import GSH.Ordinary.Scale

@[expose] public section

/-!
The two families of left displacements. The A block may select any
one of the n indicators at weight T_h. For P_h the displacement lies
in a single positive interval after 100 G_h and is a multiple of T_h.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open High

theorem lower_padding {x b q w : Int} (p : 0<q) (h : Digit q x) (v : q*w∣b) :
    Enc q w (b+x) 0 := by
  have e : (b+x)%(q*w)=x%(q*w) := by
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd v,Int.zero_add,Int.emod_emod]
  exact (Pack.split p e).2.trans (little p h)

namespace Scale
variable {k : Nat} {τ : Int} (a : Scale τ k)
noncomputable def biasA (h : Nat) := (a.lev (h+1)).T+a.w 0

noncomputable def biasP (h : Nat) := (a.lev (h+1)).W-a.unit (h+1)*a.w (h+1)

noncomputable def moveA (h : Nat) (x : Int) := a.biasA h + a.unit 0*x
noncomputable def moveP (h : Nat) (x : Int) := a.biasP h + a.unit (h+1)*x

theorem bandA (h : Nat) {x : Int} (d : Signed (a.w 0) x) :
    (a.lev (h+1)).T ≤ a.moveA h x ∧ a.moveA h x < (a.lev (h+1)).T+a.init := by
  unfold moveA biasA init
  rw [unit,Int.one_mul]
  unfold Signed at d
  omega

theorem aligned (h : Nat) : a.unit (h+1)*a.w (h+1) ∣ a.biasP h :=
  Int.dvd_sub (a.step h).align (Int.dvd_refl _)

theorem bandP (h : Nat) {x : Int} (d : Signed (a.w (h+1)) x) :
    100*(a.lev (h+1)).G < a.moveP h x ∧ a.moveP h x < (a.lev (h+1)).W ∧
    (a.lev (h+1)).T ∣ a.moveP h x := by
  have margin : 100*(a.lev (h+1)).G + 2*(a.unit (h+1)*a.w (h+1)) <
      (a.lev (h+1)).W := (a.step h).ramp
  have lo := Int.mul_lt_mul_of_pos_left d.1 (a.unit_pos (h+1))
  have hi := Int.mul_lt_mul_of_pos_left d.2 (a.unit_pos (h+1))
  rw [Int.mul_neg] at lo
  have div : (a.lev (h+1)).T ∣ a.unit (h+1) := Int.dvd_mul_left ..
  refine ⟨?_,?_,Int.dvd_trans div (Int.dvd_add
    (Int.dvd_trans (Int.dvd_mul_right _ _) (a.aligned h)) (Int.dvd_mul_right ..))⟩
  · unfold moveP biasP; omega
  · unfold moveP biasP; omega

theorem codeA_first (h : Nat) (x : Int) :
    Enc (a.unit 0) (a.w 0) (a.moveA h x) x := by
  have step : a.unit 0*a.w 0 ∣ (a.lev (h+1)).T :=
    Int.dvd_trans (a.top_dvd 0) (a.before (Nat.zero_le _))
  apply at_block (a.unit_pos _)
  rw [unit,Int.one_mul] at step ⊢
  exact Int.dvd_add step (Int.dvd_refl _)

theorem codeA_later (h j : Nat) {x : Int} (d : Signed (a.w 0) x) :
    Enc (a.unit (j+1)) (a.w (j+1)) (a.moveA h x) 0 := by
  have dup : a.unit (j+1)=2*(a.lev (j+1)).T := rfl
  have gap := a.initial_lt j
  obtain ⟨lo,hi⟩ := a.bandA h d
  by_cases lt : j<h
  · have div : a.unit (j+1)*a.w (j+1) ∣ (a.lev (h+1)).T :=
      Int.dvd_trans (a.top_dvd _) (a.before (by omega))
    rw [show a.moveA h x=(a.lev (h+1)).T+(a.w 0+x) by
      unfold moveA biasA; rw [unit,Int.one_mul,Int.add_assoc]]
    apply lower_padding (a.unit_pos _) _ div
    unfold moveA biasA at lo hi
    rw [unit,Int.one_mul] at lo hi
    unfold Digit
    omega
  · apply little (a.unit_pos _)
    have pos := (a.localBounds h).T'
    unfold Digit
    by_cases eq : h=j
    · subst h; omega
    · have t := a.before_le (i:=h+1) (j:=j) (by omega)
      have s := (a.localBounds h).L
      have e := (a.localBounds h).W
      omega

theorem codeP_same (h : Nat) (x : Int) :
    Enc (a.unit (h+1)) (a.w (h+1)) (a.moveP h x) x :=
  at_block (a.unit_pos _) x (a.aligned _)

theorem codeP_other (h j : Nat) {x : Int} (d : Signed (a.w (h+1)) x) (n : j≠h+1) :
    Enc (a.unit j) (a.w j) (a.moveP h x) 0 := by
  obtain ⟨lo,hi,div⟩ := a.bandP h d
  by_cases lt : j≤h
  · apply padding (a.unit_pos _)
    exact Int.dvd_trans (a.top_dvd _) (Int.dvd_trans (a.before lt) div)
  · apply little (a.unit_pos _)
    cases j with
    | zero => omega
    | succ j =>
      have e := a.before_le (i:=h+1) (j:=j) (by omega)
      have s := a.localBounds h
      have p := (a.localBounds j).T'
      have m := a.initial_pos
      have dup : a.unit (j+1)=2*(a.lev (j+1)).T := rfl
      unfold Digit
      have := s.L
      have := s.G
      have := s.T'
      omega

end Scale
end GSH.Ordinary
