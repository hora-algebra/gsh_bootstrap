module

public import GSH.Coarse.Weights

@[expose] public section

/-!
A lower auxiliary block may use any preassigned two-sided digit
relations. Its left contribution can vary even on the same tag.
The corresponding change of a true diagonal cannot alter any
higher digit.
-/
set_option autoImplicit false
namespace GSH.Coarse
open GSH.Ordinary Pack Stages Multiple

structure Guard (Q : Int) where
  L : Int → Prop
  R : Int → Prop
  bound : ∀ {x}, L x → Signed Q x
  good : ∀ {x y}, L x → R y → Digit Q (x+y)

variable {Q x x' y z r ε u : Int} {s k c : Nat}
  {p : Parts s} {W : Weights p}

theorem lower (pos : 0<Q) (hit : z%Q=x+y) (new : Digit Q (x'+y)) :
    (z+(x'-x))/Q=z/Q ∧ (z+(x'-x))%Q=x'+y := by
  have split := Int.emod_add_mul_ediv z Q
  exact (Int.ediv_emod_unique pos).mpr ⟨by omega,new⟩

theorem shift (pos : 0<Q) (div : ∀ i, Q∣W.q i) (hit : z%Q=x+y)
    (new : Digit Q (x'+y)) :
    W.decode (z+(x'-x))=W.decode z ∧ (z+(x'-x))/Q=z/Q := by
  have same := (lower pos hit new).1
  refine ⟨?_,same⟩
  classical
  funext j
  simp only [Weights.decode,upper pos (W.pos j.1) (div j.1) same]

theorem lower_room (p : 0<Q) (v : 0<u) (div : Q∣u) : Q≤u := by
  obtain ⟨q,r⟩ := div
  have one : 1≤q := by
    by_cases z : q≤0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) z
      omega
    omega
  rw [r]
  simpa using Int.mul_le_mul_of_nonneg_left one (Int.le_of_lt p)

theorem tolerance (pos : 0≤r) (p : 0<Q) (v : 0<u) (div : Q∣u)
    (a : Signed Q x) (a' : Signed Q x') (l : -r≤ε) (h : ε≤r) :
    -((r+2)*u)≤ε+x-x' ∧ ε+x-x'≤(r+2)*u := by
  have := lower_room p v div
  have := Int.mul_le_mul_of_nonneg_left (show 1≤u by omega) pos
  unfold Signed at *
  rw [Int.add_mul]
  omega

theorem zeros (W : Weights p) : W.Written (fun _ => 0) 0 := by
  intro i
  have n : val (p:=p) (fun _ => 0) i=0 := by
    unfold val
    induction (p i).seq with
    | nil => rfl
    | cons j l ih => simp only [value,ih,Int.mul_zero,Int.add_zero];rfl
  simp [Enc,n]

theorem stable_close {a b : Int} (pos : 0≤r) (W : Weights p) (h : Close W.N r a b) :
    ∀ j, Close ((base p).B j) (r+2) (W.decode a j) (W.decode b j) := by
  classical
  obtain ⟨e,lo,hi,eq⟩ := h
  have δ (i : Fin s) : -(r*W.q i)≤e ∧ e≤r*W.q i := by
    have := Int.mul_le_mul_of_nonneg_left (show 1≤W.q i by have := W.pos i;omega) pos
    omega
  have bound : Bounded (p:=p) (fun _ => 0) :=
    fun i => basic_signed ⟨Int.le_refl _,(base p).pos _⟩
  have other : Bounded (W.decode a) := fun i => basic_signed (W.legal _ i)
  have same : W.decode (0+a)=valSum (fun _ => 0) (W.decode a) := by
    funext i; simp [valSum]
  have modB : W.decode (b%W.N)=W.decode b := by
    funext j
    have div := W.divides j.1
    have near := (Pack.split (W.pos j.1) (Int.emod_emod_of_dvd b div)).2
    simp only [Weights.decode,near]
  have c := Weights.tolerance pos (zeros W) (zeros W) same
    (fun i => (δ i).1) (fun i => (δ i).2) (z:=b%W.N) (by rw [Int.zero_add,eq])
    bound other
  simpa only [modB,Int.zero_add] using c

end GSH.Coarse
