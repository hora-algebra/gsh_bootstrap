module

public import GSH.Late.Records

@[expose] public section

/-!
With right text and relative caps fixed, even the first late raw
answer is determined. This statement uses only that the answer
lies no earlier than the cut. The preceding bit plays no role in
propagating raw answers.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Period GSH.Mix.Products GSH.Mix.Phases
open GSH.Mix.Moving (First Reading)

variable {A M V : Type} {n k i m : Nat} {τ x y t r l u z a U : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g : Line A} {w b : Path}
    {j : Family n}

theorem truncated {w v : Line Prop} (orig : First w U a z)
    (left : a≤x) (right : x≤z)
    (matchV : ∀ i, x≤i → i<U → (w i ↔ v (i+(y-x)))) :
    First v (U+(y-x)) y (z+(y-x)) := by
  have hi := orig.hi
  refine ⟨by omega,by omega,?_,?_⟩
  · intro strict
    exact (matchV _ right (by omega)).mp (orig.hit (by omega))
  · intro i mark after
    by_cases lt : i<U+(y-x)
    · have h : w (i-(y-x)) := (matchV _ (by omega) (by omega)).mpr (by simpa using mark)
      have := orig.least _ h (by omega)
      omega
    omega

theorem opening (late : j.late=true) (hx : F.band j x) (hy : F.band j y)
    (run : Track Z f t w) (sim : Track Z g u b)
    (first : x≤(w (j.h.val+1)).raw) (second : y≤(b (j.h.val+1)).raw)
    (caps : EqualCaps F j.h.val t u x y) (same : Aligned f g x y 0 (30*F.N)) :
    (w (j.h.val+1)).raw+(y-x)=(b (j.h.val+1)).raw := by
  have ax := margin hx late
  have by' := margin hy late
  have truePrev := run.bounds j.h.val (by omega)
  have simPrev := sim.bounds j.h.val (by omega)
  have cap := RowBounds.cap_bounds F j.h.isLt t
  have space := F.level (i:=j.h.val+1) j.h.isLt
  have p := F.dp j.h.isLt
  have trial := truncated (x:=x) (y:=y) (v:=(Z j.h.val).future g)
    (run.step _ j.h.isLt).first (by omega) first (by
      intro i lo hi
      have yes := future_eq (Z j.h.val) (i:=i-x) p same (by omega) (by omega)
      rwa [show x+(i-x)=i by omega,show y+(i-x)=i+(y-x) by omega] at yes)
  have capEq : High.cap (F.lev (j.h.val+1)) t+(y-x)=High.cap (F.lev (j.h.val+1)) u := by
    have := caps j.h.val (Nat.le_refl _) j.h.isLt
    omega
  rw [capEq] at trial
  have simFirst := (sim.step _ j.h.isLt).first
  exact trial.unique ⟨second,simFirst.hi,simFirst.hit,
    fun i mark min => simFirst.least i mark (by omega)⟩

theorem tomorrow (hx : F.band j x) (run : Track Z f t w) (sim : Track Z g u b)
    (caps : EqualCaps F j.h.val t u x y) (same : Aligned f g x y 0 (30*F.N))
    (lo : j.h.val<i) (hi : i<n)
    (prev : (w i).raw+(y-x)=(b i).raw) :
    (w (i+1)).raw+(y-x)=(b (i+1)).raw ∧
    (w (i+1)).rep+(y-x)=(b (i+1)).rep ∧ (w (i+1)).bit=(b (i+1)).bit := by
  have rad := F.rp hi
  have prevData := run.bounds i (by omega)
  have room := RowBounds.room hx (Nat.le_trans (RowBounds.first j).2 lo) hi
  have space := F.level (i:=i+1) hi
  have px := (F.band_width hx).1
  have width := RowBounds.cap_bounds F hi t
  have trial := RowBounds.letters (Z i) (run.step _ hi) (F.radpos hi) (F.dp hi)
    same (by omega) (by omega)
  have capEq : cap (F.lev (i+1)) t+(y-x)=cap (F.lev (i+1)) u := by
    have := caps i (by omega) hi
    omega
  rw [capEq,show (w i).raw+(F.lev (i+1)).C+(y-x)=(b i).raw+(F.lev (i+1)).C by omega] at trial
  have e := trial.unique (sim.step i hi) (F.sep Z g hi) (by unfold GSH.Mix.Moving.Near;omega)
  simpa only [RowBounds.move,reading,Reading.mk.injEq] using e

end GSH.Late
