module

public import GSH.Late.Front

@[expose] public section

/-!
A late trial on a long answer passes every universal left test
at its own cut. The same sleeve and data will be used for every
eligible cut in that band.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Period GSH.Mix.Products

variable {A M V : Type} {n k i : Nat} {τ x y t l r : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g u : Line A} {w b : Path}
    {j : Family n} {c : Word A} (T : Action A M V)

theorem left_bound (run : Track Z f t w) (pos : 0≤x) (i : Nat) :
    0≤point n w x i ∧ point n w x i≤x := by
  unfold point
  split
  · next h => have := run.bounds i h; omega
  · omega

theorem clipped (late : j.late=true) (on : F.band j x)
    (a : Track Z f t w) (d : Track Z g r b)
    (earlier : ∀ i, i≤j.h.val → w i=b i)
    (atJ : min (w (j.h.val+1)).rep x=min (b (j.h.val+1)).rep x)
    (i : Nat) :
    point n w x i=point n b x i := by
  unfold point
  split
  · next hi =>
    by_cases lo : i≤j.h.val
    · rw [earlier i lo]
    by_cases eq : i=j.h.val+1
    · rw [eq]; exact atJ
    have := later a (j:=j) (by omega) hi
    have := later d (j:=j) (by omega) hi
    have := margin on late
    omega
  · rfl

theorem intended (late : j.late=true) (on : F.band j x)
    (a : Track Z f t w) (small : SmallBefore F w j.h.val)
    (post : x≤(w (j.h.val+1)).raw)
    (pos : 0<(c.length:Int)) (collar : sleeve F j c f x) :
    passed T F Z j c (record T j f w x) (cut f 0 x) := by
  intro g y r b yy d eq other
  have size := congrArg List.length eq
  rw [cut_len,cut_len] at size
  have left := F.band_width on
  have right := F.band_width yy
  have : y=x := by omega
  subst y
  have word := same_of_cut eq.symm
  have mid := F.cut_in on
  have prior : ∀ i, i≤j.h.val → w i=b i :=
    fun i hi => prefix_eq a d (j:=j.h.val) (by omega)
      (fun _ l h => word _ l (by omega)) (.inr small) hi
  obtain ⟨go,bit,pt⟩ := current late on a d (prior _ (Nat.le_refl _))
    (determined pos collar other word) post
  refine ⟨go,?_⟩
  funext i
  have fixed := clipped late on a d prior pt
  unfold record
  rw [←fixed i.val,←fixed (i.val+1)]
  have op := left_bound a left.1 i.val
  have cl := left_bound a left.1 (i.val+1)
  unfold block
  rw [cut_sub word op.1 cl.2]
  split
  · next lo =>
    by_cases early : i.val≤j.h.val
    · rw [prior _ early]
    rw [show i.val=j.h.val+1 by omega,bit]
  · rfl

theorem use (late : j.late=true) (on : F.band j x)
    (actual : Track Z f t w) (small : SmallBefore F w j.h.val)
    (post : x≤(w (j.h.val+1)).raw)
    (pos : 0<(c.length:Int)) (collar : sleeve F j c f x)
    {d : Data n M} (equal : record T j f w x=d) :
    passed T F Z j c d (cut f 0 x) := by
  rw [←equal]
  exact intended T late on actual small post pos collar

end GSH.Late
