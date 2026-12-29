module

public import GSH.Scaled.Codes

@[expose] public section

/-!
Bounds for the physical letter index, including an arbitrary signed
guard g and a legal fine remainder α. For a late trial g is chosen
nonnegative so that the synthetic multiple precedes the actual cut.
-/
set_option autoImplicit false
namespace GSH.Scaled.Root
open Ordinary
variable {τ : Int} {k i j : Nat} {x α g : Int} (R : Root τ k)

def offset (g α : Int) := α+R.D*g
noncomputable def cut (i h : Nat) (x g α : Int) := α+R.D*(R.move i h x+g)

theorem cut_eq (i h : Nat) (x g α : Int) :
    R.cut i h x g α=R.a.bias i h+R.a.unit i*R.virtual i x + R.offset g α := by
  rw [cut,offset,Int.mul_add,R.scaled_move]
  omega

theorem offset_bounds (gg : Signed R.Q g) (aa : Digit R.D α) :
    Signed (R.D*R.Q) (R.offset g α) := by
  have l := Int.mul_lt_mul_of_pos_left gg.1 R.dp
  have u := Int.mul_le_mul_of_nonneg_left (show g+1≤R.Q from gg.2) (Int.le_of_lt R.dp)
  rw [Int.mul_neg] at l
  rw [Int.mul_add,Int.mul_one] at u
  unfold offset Signed
  unfold Digit at aa
  omega

theorem offset_le (gg : Signed R.Q g) (aa : Digit R.D α) :
    Signed (R.a.w 0) (R.offset g α) := by
  have d := R.offset_bounds gg aa
  have := R.scale
  unfold Signed at *
  omega

theorem off_pos (lo : 0≤g) (aa : Digit R.D α) : 0≤R.offset g α :=
  Int.add_nonneg aa.1 (Int.mul_nonneg (Int.le_of_lt R.dp) lo)

theorem in_A (h : Nat) (d : Signed (R.width 0) x) (gg : Signed R.Q g)
    (aa : Digit R.D α) :
    (R.a.lev (h+1)).T≤R.cut 0 h x g α ∧
    R.cut 0 h x g α < (R.a.lev (h+1)).T+R.a.init := by
  have before := Int.mul_le_mul_of_nonneg_left (show -(R.first)≤x-1 by
    rw [width] at d; unfold Signed at d;omega) (Int.le_of_lt R.ep)
  have after := Int.mul_le_mul_of_nonneg_left
    (show x+1≤R.first from d.2) (Int.le_of_lt R.ep)
  rw [Int.mul_neg,Int.mul_sub,Int.mul_one] at before
  rw [Int.mul_add,Int.mul_one] at after
  have o := R.offset_bounds gg aa
  have := R.filled_le
  have e : Signed (R.a.w 0) (R.D*R.Q*x+R.offset g α) := by
    unfold Signed at *
    omega
  rw [cut_eq,virtual,Ordinary.Scale.unit,Int.one_mul,Int.add_assoc,Ordinary.Scale.bias]
  simpa only [Ordinary.Scale.moveA,Ordinary.Scale.unit,Int.one_mul] using R.a.bandA h e

theorem in_P (j h : Nat) (d : Signed (R.width (j+1)) x) (_gg : Signed R.Q g)
    (_aa : Digit R.D α) :
    100*(R.a.lev (j+1)).G<R.cut (j+1) h x g α-R.offset g α ∧
    R.cut (j+1) h x g α-R.offset g α<(R.a.lev (j+1)).W ∧
    (R.a.lev (j+1)).T ∣ R.cut (j+1) h x g α-R.offset g α := by
  rw [R.cut_eq,Int.add_sub_cancel]
  exact R.a.bandP j d

theorem in_P_end (j h : Nat) (d : Signed (R.width (j+1)) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    R.cut (j+1) h x g α<(R.a.lev (j+1)).W := by
  have after := Int.mul_le_mul_of_nonneg_left
    (show x+1≤R.a.w (j+1) from d.2) (Int.le_of_lt (R.a.unit_pos (j+1)))
  rw [Int.mul_add,Int.mul_one] at after
  have dup : R.a.unit (j+1)=2*(R.a.lev (j+1)).T := rfl
  have e := R.a.initial_lt j
  have f := (R.offset_le gg aa).2
  have z := R.a.pos 0
  unfold Ordinary.Scale.init at e
  rw [cut_eq,Ordinary.Scale.bias,Ordinary.Scale.biasP,virtual]
  omega

theorem in_P_start (j h : Nat) (d : Signed (R.width (j+1)) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    99*(R.a.lev (j+1)).G<R.cut (j+1) h x g α := by
  have p := R.a.pos 0
  have o := (R.offset_le gg aa).1
  have l := (R.in_P j h d gg aa).1
  have e := (R.a.localBounds j).G
  have v := R.a.initial_lt j
  unfold Ordinary.Scale.init at e v
  omega

end GSH.Scaled.Root

