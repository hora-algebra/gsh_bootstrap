module

public import GSH.Physical.Late
public import GSH.Late.Assembly

@[expose] public section

/-!
The left checks its terminal offset against the same sleeve as
in the ordinary proof. The suffix then continues that check
from the actual cut. Only the earlier normalized displacement
has to be a multiple of T.
-/
set_option autoImplicit false
namespace GSH.Physical
open GSH.Scan GSH.Avoider
open GSH.High (Track Family Markers Line cut Aligned EqualCaps block)
open GSH.Mix.Period

variable {A M V : Type} {n k i j : Nat} {τ u v x y o t r : Int}
    {F : High.Frame n τ k} {Z : Markers A F} {f h g : Line A} {w b : Path}
    {s : Family n} {c : Word A}
open GSH.Late (Data sleeve passed)

def checked (T : Action A M V) (Z : Markers A F) (s : Family n)
    (o : Int) (c : Word A) (d : Data n M) (p : Word A) :=
  ∃ g y, Band F s o y ∧ cut g 0 y=p ∧ sleeve F s c g (y-o) ∧
    passed T F Z s c d (cut g 0 (y-o))

theorem nonnegative (h : Band F s o x) : 0≤x-o ∧ 0≤x := by
  have := (F.band_width h.2.2.2.1).1
  have := h.2.1
  omega


theorem restore {T : Action A M V} {d : Data n M} (hy : Band F s o y)
    (test : checked T Z s o c d (cut h 0 y)) :
    ∃ g, Same 0 y g h ∧ sleeve F s c g (y-o) ∧
    passed T F Z s c d (cut h 0 (y-o)) := by
  obtain ⟨g,y',hy',eq,sl,p⟩ := test
  have length := congrArg List.length eq
  rw [High.cut_len,High.cut_len] at length
  have := nonnegative hy
  have := nonnegative hy'
  have de : y'=y := by omega
  subst y'
  have same := High.same_of_cut eq
  rw [High.cut_sub same (i:=0) (Int.le_refl _) (show y-o≤y by have := hy.2.1;omega)] at p
  exact ⟨g,same,sl,p⟩

theorem reconstruct (hy : Band F s o y) (pos : 0<(c.length:Int))
    (sl : sleeve F s c f (x-o)) (other : sleeve F s c g (y-o))
    (left : Same 0 y g h) (right : Aligned f h x y 0 (30*F.N)) :
    Aligned f h (x-o) (y-o) 0 (30*F.N) := by
  obtain ⟨u,pu,cu,fx⟩ := sl
  obtain ⟨v,pv,cv,gy⟩ := other
  have eq := one pos pu pv (High.same_of_cut (cu.trans cv.symm))
  subst v
  intro i lo hi
  have := hy.2.1
  have := hy.2.2.1
  have := nonnegative hy
  by_cases before : i<o
  · exact (fx i lo (by omega)).trans ((gy i lo (by omega)).symm.trans
      (left _ (by omega) (by omega)))
  · have same := right (i-o) (by omega) (by omega)
    unfold High.shift at same ⊢
    rwa [show x-o+i=x+(i-o) by omega,show y-o+i=y+(i-o) by omega]

end GSH.Physical
