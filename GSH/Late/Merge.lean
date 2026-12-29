module

public import GSH.Late.RightEnds

@[expose] public section

/-!
Every tape entry is the product of a checked left piece and a
right piece on the shared suffix. The terminal edge is treated
separately with the same product decomposition.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider

variable {A M V : Type} {n k i m : Nat} {τ x y t r l u : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g : Line A} {w b : Path}
    {j : Family n} (T : Action A M V)

theorem advance (run : Track Z f t w) (hi : i<n) :
    (w i).rep≤(w (i+1)).rep := by
  have := run.step_bounds hi
  have := run.bounds i (by omega)
  omega

theorem same_edge (run : Track Z f t w) (sim : Track Z g u b)
    (hx : F.band j x) (same : Aligned f g x y 0 (30*F.N))
    (data : record T j f w x=record T j g b y)
    (lo : Connected w b x y i) (hi : Connected w b x y (i+1)) (ok : i<n) :
    edge (block T f) w i=edge (block T g) b i := by
  have := run.bounds (i+1) ok
  have := F.level (i:=i+1) ok
  have := F.band_width hx
  have e := suffix T same lo.2 hi.2 (by omega) (by omega)
  unfold edge
  rw [clip T (advance run ok) f x,clip T (advance sim ok) g y,
    prefix_edge T data ok,e,lo.1,hi.1]

theorem same_last (run : Track Z f t w) (sim : Track Z g u b)
    (hx : F.band j x) (hy : F.band j y) (same : Aligned f g x y 0 (30*F.N))
    (data : record T j f w x=record T j g b y)
    (lo : Connected w b x y n) (minR : 10*F.N≤r) (maxR : r≤25*F.N) :
    last (block T f) (x+r) w n=last (block T g) (y+r) b n := by
  have := run.bounds n (Nat.le_refl _)
  have := sim.bounds n (Nat.le_refl _)
  have := F.level (Nat.le_refl _)
  have := F.band_width hx
  have := F.band_width hy
  have e := suffix T same lo.2 (c:=x+r) (d:=y+r) (by omega) (by omega) (by omega)
  unfold last
  rw [clip T (show (w n).rep≤x+r by omega) f x,
      clip T (show (b n).rep≤y+r by omega) g y,
      Int.min_eq_right (show x≤x+r by omega),Int.min_eq_right (show y≤y+r by omega),
      Int.max_eq_left (show x≤x+r by omega),Int.max_eq_left (show y≤y+r by omega),
      prefix_last T data,e,lo.1]

theorem agree (late : j.late=true) (hx : F.band j x) (hy : F.band j y)
    (run : Track Z f t w) (sim : Track Z g u b)
    (first : x≤(w (j.h.val+1)).raw) (second : y≤(b (j.h.val+1)).raw)
    (caps : EqualCaps F j.h.val t u x y) (same : Aligned f g x y 0 (30*F.N))
    (data : record T j f w x=record T j g b y)
    (minR : 10*F.N≤r) (maxR : r≤25*F.N) :
    tape (block T f) w n=tape (block T g) b n ∧
    last (block T f) (x+r) w n=last (block T g) (y+r) b n := by
  have all := right_all T late hx hy run sim first second caps same data
  refine ⟨?_,same_last T run sim hx hy same data (all n (Nat.le_refl _)) minR maxR⟩
  funext i
  exact same_edge T run sim hx same data (all _ (Nat.le_of_lt i.isLt)) (all _ i.isLt) i.isLt

end GSH.Late
