module

public import GSH.Avoider.Offers
public import GSH.High.Thin

@[expose] public section

/-! A literal low-period interval of length d*m contains m
consecutive copies of one of the forbidden nonempty words. -/
set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Period GSH.Avoider

variable {α : Type} {f : Line α} {p l : Int}

theorem cut_power (per : Periodic p f) (pos : 0<p) (l : Int) (m : Nat) :
    cut f l (l+m*p)=power (cut f l (l+p)) m := by
  induction m with
  | zero => simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero,power,cut_empty (Int.le_refl _)]
  | succ m ih =>
    have nonneg := Int.mul_nonneg (Int.natCast_nonneg m) (Int.le_of_lt pos)
    have eq : cut f (l+m*p) (l+m*p+p)=cut f l (l+p) := by
      have same : shift f (m*p)=f := by
        funext i
        unfold shift
        rw [Int.add_comm,per.natural]
      rw [show l+m*p=m*p+l by omega, Int.add_assoc,←cut_shift,same]
    rw [power,show l+((m+1:Nat):Int)*p=l+m*p+p by push_cast; grind,
      cut_add (i:=l+m*p) (by omega) (by omega),ih,eq]

theorem literal_factor (a : α) (w : Word α) {l r : Int}
    (left : 0≤l) (right : r≤w.length) (order : l≤r) :
    ∃ x y, w=x++(cut (line a w) l r++y) := by
  let i := l.toNat
  let j := r.toNat
  have hi : i≤j := by unfold i j; omega
  have hj : j≤w.length := by unfold j; omega
  have eq : cut (line a w) l r=part w i j := by
    have read := cut_line a w hi hj
    rwa [show (i:Int)=l by unfold i; omega,show (j:Int)=r by unfold j; omega] at read
  refine ⟨w.take i,w.drop j,?_⟩
  rw [eq,part,←show (w.drop i).drop (j-i)=w.drop j by
    rw [List.drop_drop,Nat.add_sub_of_le hi],List.take_append_drop,List.take_append_drop]

theorem Thin.high_of_avoid (b : Thin α) (a : α) {m : Nat} (pos : 0<m)
    {w : Word α} (ok : Avoider.avoid α b.d.toNat m w) :
    b.High (b.d.toNat*m) (line a w) 0 w.length := by
  rintro l r lo hi length ⟨p,f,pp,bp,per,read⟩
  have many : 0<(m:Int) := by omega
  have enough := Int.mul_le_mul_of_nonneg_right bp (Int.le_of_lt many)
  have lit := Int.mul_pos many pp
  rw [Int.natCast_mul,Int.toNat_of_nonneg (show 0≤b.d by omega)] at length
  rw [Int.mul_comm p] at enough
  have stop : l+m*p≤r := by omega
  obtain ⟨x,y,eq⟩ := literal_factor a w lo (Int.le_trans stop hi) (by omega)
  rw [cut_sub read (Int.le_refl _) stop,cut_power per pp] at eq
  exact ok (cut f l (l+p)) (by rw [cut_len]; omega) (by rw [cut_len]; omega) x y eq

end GSH.High
