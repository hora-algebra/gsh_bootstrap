module

public import GSH.Late.Intended

@[expose] public section

/-!
All allowed late displacements have the same lifted phase. Each
clipped endpoint is either completely before the periodic part, or
equals the cut itself. This leaves exactly one possible nontrivial
case, covered by the finite recurrence lemma.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Period GSH.Mix.Products GSH.Mix.Phases

variable {A M V : Type} {n k i m : Nat} {τ x y t l r q : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g u : Line A} {w b : Path}
    {j : Family n} (T : Action A M V)

theorem above (late : j.late=true) (on : F.band j x)
    (far : (F.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw) :
    x≤(w (j.h.val+1)).raw := by
  have := margin on late
  omega

theorem endpoint (late : j.late=true) (a : Track Z f t w)
    (far : (F.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw)
    (hx : F.band j x) (hy : F.band j y) (i : Nat) :
    point n w x i=point n w y i ∧ point n w x i≤(F.lev (j.h.val+1)).G ∨
      point n w x i=x ∧ point n w y i=y := by
  have mx := margin hx late
  have my := margin hy late
  unfold point
  split
  · next hi =>
    by_cases lo : i≤j.h.val
    · have := initial a lo
      omega
    by_cases eq : i=j.h.val+1
    · rw [eq]
      have b := a.step_bounds j.h.isLt
      have := a.bounds j.h.val (by omega)
      cases e : (w (j.h.val+1)).bit with
      | true => have := b.2.2.2.2.2.2.2 e; omega
      | false => have := b.2.2.2.2.2.2.1 e; omega
    have := later a (j:=j) (by omega) hi
    omega
  · exact Or.inr ⟨rfl,rfl⟩

theorem lifted (late : j.late=true) (hx : F.band j x) (pq : 0<q)
    (sm : q<(F.lev (j.h.val+1)).d) :
    q*τ∣x := by
  simp only [Frame.band,late,↓reduceIte] at hx
  exact Int.dvd_trans ((F.growth _ j.h.isLt).phase q pq sm) hx.2.2

variable {H : Frame n (product m) k}

theorem stable (small : GSH.Mix.Small (fun _ : M => True) m)
    (late : j.late=true) (hx : H.band j x) (hy : H.band j y)
    (lo : l≤(H.lev (j.h.val+1)).G) (period : Pure H j f) (xy : x≤y) :
    block T f l x=block T f l y := by
  obtain ⟨q,u,pq,sm,per,word⟩ := period late
  have xq := lifted late hx pq (by omega)
  have yq := lifted late hy pq (by omega)
  have phase := (Int.emod_eq_zero_of_dvd xq).trans (Int.emod_eq_zero_of_dvd yq).symm
  have mx := margin hx late
  have my := margin hy late
  have pos := prod_pos m
  have mul := Int.mul_le_mul_of_nonneg_left sm (Int.le_of_lt pos)
  rw [Int.mul_sub,Int.mul_one] at mul
  exact (GSH.Mix.Products.split (segments T f) small pq per word phase xy
    (by omega) (by omega) (by omega)
    (Int.le_refl (y+product m*q))).1

end GSH.Late
