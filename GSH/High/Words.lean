module

public import GSH.Avoider.Local
public import GSH.Mix.Markers

@[expose] public section

/-!
Passage between finite words and strings on the line. All local data
will be insensitive to the default character where the requested
interval exists. The outer case of an empty alphabet is separate.
-/

set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Period GSH.Mix.Keys GSH.Avoider

abbrev Line (A : Type) := Int → A
variable {A : Type} {f u v : Line A} {l r i j x y z : Int}

def cut (f : Line A) (l r : Int) : Word A :=
  (List.range (r-l).toNat).map fun (i : Nat) => f (l+i)

theorem cut_len (f : Line A) (l r : Int) : (cut f l r).length=(r-l).toNat := by
  simp [cut]

theorem cut_get (f : Line A) (l r : Int) (n : Nat) (h : n < (cut f l r).length) :
    (cut f l r)[n]=f (l+n) := by simp [cut]

theorem cut_empty (e : r ≤ l) : cut f l r = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [cut_len]; omega

theorem cut_same (h : Same l r f u) : cut f l r=cut u l r := by
  apply List.map_congr_left
  intro n he
  have := List.mem_range.mp he
  exact h _ (by omega) (by omega)

theorem cut_sub (h : Same l r f u) (a : l ≤ i) (b : j ≤ r) :
    cut f i j=cut u i j :=
  cut_same fun n x y => h n (by omega) (by omega)

theorem cut_add (a : l ≤ i) (b : i ≤ r) :
    cut f l r=cut f l i ++ cut f i r := by
  unfold cut
  rw [show (r-l).toNat=(i-l).toNat+(r-i).toNat by omega,List.range_add,List.map_append]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply]
  congr 1
  omega

def shift (f : Line A) (k : Int) : Line A := fun i => f (k+i)
theorem cut_shift (f : Line A) (k l r : Int) : cut (shift f k) l r=cut f (k+l) (k+r) := by
  unfold cut
  rw [show k+r-(k+l)=r-l by omega]
  apply List.map_congr_left
  intro _ _
  simp [shift,Int.add_assoc]

theorem displace (h : MatchAt f u x y r) (a : 0≤i) (b : j≤r) :
    cut f (x+i) (x+j) = cut u (y+i) (y+j) := by
  rw [← cut_shift,← cut_shift]
  exact cut_same fun n lo hi => h n (by omega) (by omega)

theorem same_of_cut (h : cut f l r=cut u l r) : Same l r f u := by
  intro n lo hi
  have e := cut_get f l r (n-l).toNat (by rw [cut_len]; omega)
  have d := cut_get u l r (n-l).toNat (by rw [cut_len]; omega)
  have z := congrArg (fun (s : List A) => s[(n-l).toNat]?) h
  simp only [List.getElem?_eq_getElem (show (n-l).toNat<(cut f l r).length by rw [cut_len]; omega),
    List.getElem?_eq_getElem (show (n-l).toNat<(cut u l r).length by rw [cut_len]; omega),
    e,d,Option.some.injEq] at z
  rw [show l+((n-l).toNat:Int)=n by omega] at z
  exact z

def line (a : A) (w : Word A) : Line A := fun i => (w[i.toNat]?).getD a

variable {a : A} {w : Word A} {p q n : Nat}

theorem line_get (lo : 0≤i) (hi : i<w.length) :
    line a w i=w[i.toNat]'(by omega) := by
  simp only [line,List.getElem?_eq_getElem (show i.toNat<w.length by omega),Option.getD_some]

theorem cut_line (a : A) (w : Word A) (e : p ≤ q) (h : q ≤ w.length) :
    cut (line a w) p q = part w p q := by
  apply List.ext_getElem
  · simp [part,cut_len]
    omega
  intro i he _
  rw [cut_get]
  rw [cut_len] at he
  rw [line_get (by omega) (by omega)]
  simp [part,show ((p:Int)+i).toNat=p+i by omega]

theorem take_line (_t : n ≤ w.length) : Same 0 n (line a (w.take n)) (line a w) := by
  intro i lo hi
  have := List.getElem?_take_of_lt (l:=w) (show i.toNat<n by omega)
  simp [line,this]

theorem window (w : Word A) (p n : Nat) : Same 0 n
    (line a ((w.drop p).take n)) (shift (line a w) p) := by
  intro i lo hi
  simp only [line,shift]
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show ((p:Int)+i).toNat=p+i.toNat by omega]

theorem past_window (a : A) (w : Word A) (p n : Nat) (le : n≤p) : Same 0 n
    (line a ((w.take p).drop (p-n))) (shift (line a w) (p-(n:Int))) := by
  intro i lo hi
  simp only [line,shift]
  rw [List.getElem?_drop,List.getElem?_take_of_lt (by omega),
    show ((p:Int)-n+i).toNat=p-n+i.toNat by omega]

theorem line_cut (a : A) (f : Line A) (l r : Int) :
    Same 0 (r-l) (line a (cut f l r)) (shift f l) := by
  intro i lo hi
  rw [line_get lo (by rw [cut_len]; omega),cut_get]
  simp [shift,Int.toNat_of_nonneg lo]

theorem line_part (a : A) (w : Word A) (p q : Nat) :
    Same 0 (q-p : Int) (line a (part w p q)) (shift (line a w) p) := by
  exact fun i l u => window _ p (q-p) i l (by omega)

theorem same_lower (q : Same l r f u) (b : x≤z+l) (h : z+r≤y)
    (e : Same x y (shift u (-z)) v) : Same l r f (shift v z) := by
  intro i lo hi
  have t := e (z+i) (by omega) (by omega)
  unfold shift at *
  rw [show -z+(z+i)=i by omega] at t
  exact (q _ lo hi).trans t

end GSH.High
