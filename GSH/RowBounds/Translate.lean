module

public import GSH.High.Tracks

@[expose] public section

/-!
Capped first hits use only [reference−rho,cap). Translate their
coordinates against a single reference suffix, even if the available
word starts in the interior of the original line. A pure interval
can canonically absorb a variable reference.
-/
set_option autoImplicit false
namespace GSH.RowBounds
open GSH.High GSH.Mix.Moving GSH.Mix.Keys GSH.Mix.Period GSH.Mix.Runs

variable {U ρ x y l r d g : Int} {a : Reading} {w v : Int → Prop}

/-- Coordinates of the same reading when every position increases by d. -/
def move (a : Reading) (d : Int) : Reading :=
  ⟨a.answer+d,a.rep+d,a.back⟩

theorem basic (h : Reads w U U ρ x a) (p : 0≤ρ) :
    x≤a.answer ∧ a.answer≤U ∧ x-ρ≤a.rep ∧ a.rep≤a.answer := by
  have lo := h.first.lo
  have hi := h.first.hi
  refine ⟨lo,hi,?_⟩
  cases e : a.back with
  | true => have := h.backHit e; omega
  | false =>
    have := h.repEq e
    split at this <;> omega

theorem transport (h : Reads w U U ρ x a) (p : 0≤ρ)
    (same : ∀ i, x-ρ≤i → i<U → (w i ↔ v (i+d))) :
    Reads v (U+d) (U+d) ρ (x+d) (move a d) := by
  have b := basic h p
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> simp only [move]
  · omega
  · omega
  · intro less
    exact (same _ (by omega) (by omega)).mp (h.first.hit (by omega))
  · intro i mark lower
    by_cases lt : i<U+d
    · have t : w (i-d) := (same _ (by omega) (by omega)).mpr (by simpa using mark)
      have := h.first.least _ t (by omega)
      omega
    · omega
  · intro bit
    obtain ⟨hit,min,max⟩ := h.backHit bit
    exact ⟨(same _ min (by omega)).mp hit,by omega,by omega⟩
  · intro bit i mark lower
    by_cases lt : i<U+d
    · have t : w (i-d) := (same _ (by omega) (by omega)).mpr (by simpa using mark)
      have := h.noBack bit _ t (by omega)
      omega
    · omega
  · intro bit
    have := h.repEq bit
    omega

theorem canonical (h : Reads w U U ρ x a) (p : 0≤ρ)
    (xl : l≤x-ρ) (xh : x≤r) (yl : l≤y-ρ) (yh : y≤r) (large : r≤U)
    (free : ∀ i, l≤i → i<r → ¬w i) :
    Reads w U U ρ y a := by
  have b := basic h p
  have bit : a.back=false := by
    cases e : a.back with
    | false => rfl
    | true =>
      obtain ⟨hit,z,t⟩ := h.backHit e
      exact False.elim (free _ (by omega) (by omega) hit)
  have late : r≤a.answer := by
    by_cases n : a.answer<r
    · exact False.elim (free _ (by omega) n (h.first.hit (by omega)))
    omega
  have post (i : Int) (hi : w i) (lo : y-ρ≤i) : r≤i := by
    by_cases n : i<r
    · exact False.elim (free _ (by omega) n hi)
    omega
  refine ⟨⟨by omega,h.first.hi,h.first.hit,?_⟩,?_,?_,h.repEq⟩
  · intro i hit lower
    have := post _ hit (by omega)
    exact h.first.least _ hit (by omega)
  · simp [bit]
  · intro _ i mark lower
    have := post _ mark lower
    omega

variable {A : Type} {f u : Line A} {m : Nat}

theorem separated (z : Ranks A g m) (width : 3*ρ≤g) :
    GSH.Mix.Moving.Spaced (z.future f) ρ := by
  intro i j wi wj a b
  by_cases lt : i<j
  · have := z.fwd_space _ i j wi wj lt
    omega
  by_cases gt : j<i
  · have := z.fwd_space _ j i wj wi gt
    omega
  omega

theorem unmarked (z : Ranks A g m) (h : Low (g-1) l r f)
    (lo : l≤x) (hi : x+61*g≤r) (_p : 0<g) :
    ¬z.future f x := by
  intro hit
  obtain ⟨q,b,good,small,per,matchB⟩ := h
  exact hit.1 ⟨q,b,good,small,per,fun i a c => matchB i (by omega) (by omega)⟩

theorem letters (z : Ranks A g m) (h : Reads (z.future f) U U ρ x a) (p : 0≤ρ)
    (q : 0<g) (same : Aligned f u l r 0 y) (xl : l≤x-ρ) (yr : U+61*g≤l+y) :
    Reads (z.future u) (U+(r-l)) (U+(r-l)) ρ (x+(r-l)) (move a (r-l)) := by
  apply transport h p
  intro i lo hi
  have b := future_eq z q (i:=i-l) same (by omega) (by omega)
  rwa [show l+(i-l)=i by omega,show r+(i-l)=i+(r-l) by omega] at b

end GSH.RowBounds
