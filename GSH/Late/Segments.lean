module

public import GSH.High.Fixed
public import GSH.RowBounds.Windows

@[expose] public section

/-!
Products of clipped intervals, and purity when the first answer
reaches the long regime. The product arguments do not assume any
cancellation law.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Products

variable {A M V : Type} {n k i j : Nat} {τ x y t l r : Int}
    {F : Frame n τ k} {Z : Markers A F} {f u : Line A} {w : Path}
    (T : Action A M V)

def segments (T : Action A M V) (f : Line A) : GSH.Mix.Products.Map f M where
  val := block T f
  mul := T.mul
  cat := by
    intro x y z a b
    unfold block
    rw [cut_add a b,T.append]
  congr := by
    intro x y k h eq
    have e := displace (i:=0) (j:=k) eq (Int.le_refl 0) (Int.le_refl k)
    simpa [block] using congrArg T.prod e

theorem clip (ordered : l≤r) (f : Line A) (x : Int) :
    block T f l r =
      T.mul (block T f (min l x) (min r x)) (block T f (max l x) (max r x)) := by
  unfold block
  rw [←T.append]
  by_cases z : x≤l
  · rw [Int.min_eq_right z,Int.min_eq_right (by omega),
      Int.max_eq_left z,Int.max_eq_left (by omega),cut_empty (Int.le_refl x)]
    simp
  by_cases z' : r≤x
  · rw [Int.min_eq_left (by omega),Int.min_eq_left z',
      Int.max_eq_right (by omega),Int.max_eq_right z',cut_empty (Int.le_refl x)]
    simp
  rw [Int.min_eq_left (by omega),Int.min_eq_right (by omega),
    Int.max_eq_right (by omega),Int.max_eq_left (by omega),cut_add (show l≤x by omega) (by omega)]

theorem band (a : Track Z f t w) (hi : i<n)
    (far : (F.lev (i+1)).B≤3*(w (i+1)).raw) :
    let q := F.lev (i+1)
    Low (q.d-1) (98*q.G) (q.W+2*q.G) f := by
  have y := F.growth _ hi
  have b := a.bounds i (by omega)
  have read := (a.step _ hi).first
  simp only [reading] at read
  rcases F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have := y.R
  have := Int.mul_nonneg (show 0≤(↑(k^(20*(F.lev (i+1)).d).toNat : Nat):Int) by omega)
    (Int.le_of_lt (F.dp hi))
  dsimp only
  rw [show 98*(F.lev (i+1)).G=100*(F.lev (i+1)).G-2*(F.lev (i+1)).G by omega]
  exact (Z i).band (M:=(F.lev (i+1)).W) (Γ:=(F.lev (i+1)).G) (R:=(F.lev (i+1)).R)
    (F.dp hi) (by omega) read (by omega) (by omega) (by omega) (by omega)

end GSH.Late
