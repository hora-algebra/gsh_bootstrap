module

public import GSH.Mix.Angular
public import GSH.Mix.Fine

@[expose] public section

/-!
Translating a comparison of the angular readings at two positions by
a shared displacement. This yields the estimates in (14.4), (16.2)
and (16.7), without presupposing any grid translation over the break.
-/

set_option autoImplicit false
namespace GSH.Mix.Shift

open GSH.Mix.Carry
open GSH.Mix.Angular

variable {D N a b r u v J F δ ε : Int}

theorem unscale (p : 0<D) (near : Close (N*D) (a*D) (b*D) (r*D)) :
    Close N a b r := by
  obtain ⟨k,lo,hi⟩ := near
  refine ⟨k,?_⟩
  apply GSH.Mix.Angular.scale_bound p
  · rw [Int.neg_mul,Int.add_mul,Int.sub_mul,Int.mul_assoc k]
    exact lo
  · rw [Int.add_mul,Int.sub_mul,Int.mul_assoc k]
    exact hi

structure Point (D N : Int) where
  pos : Int
  top : Int
  extra : Int
  angle : Int
  digit : Int
  ok : Actual D N pos top extra angle digit

namespace Point
variable {u v u' v' : Point D N}

theorem positive (x : Point D N) : 0 < D := by
  obtain ⟨l,r⟩ := x.ok.rem
  omega

/-- In a single comparison interval, the grid lengths are equal
modulo N D up to at most D extra letters. -/
def Aligned (u v : Point D N) : Prop :=
  ∃ j ε, u.top-v.top=(j*N)*D+ε ∧ -D≤ε ∧ ε≤D

theorem variation (h : Aligned u v) :
    Close (N*D) ((u.angle-v.angle)*D) (v.pos-u.pos) (3*D) := by
  obtain ⟨j,ε,tiles,lo,hi⟩ := h
  exact (GSH.Mix.Angular.direction u.ok v.ok tiles lo hi).mono (by omega)

theorem distinct (h : Aligned u v)
    (apart : 3*D < v.pos-u.pos ∨ 3*D < u.pos-v.pos)
    (short : v.pos-u.pos < N*D-3*D ∧ u.pos-v.pos < N*D-3*D) :
    u.angle ≠ v.angle := by
  obtain ⟨j,ε,tiles,lo,hi⟩ := h
  exact GSH.Mix.Angular.separated u.ok v.ok tiles lo hi (by omega) (by omega)

/-- The two short comparisons may sit arbitrarily far apart. -/
theorem shared (a : Aligned u' u) (b : Aligned v' v)
    (shift : u'.pos-u.pos=v'.pos-v.pos) :
    Close N (u'.angle-v'.angle) (u.angle-v.angle) 6 := by
  have first := variation a
  have second := variation b
  rw [show v.pos-v'.pos=u.pos-u'.pos by omega] at second
  have q := first.via second
  apply unscale u.positive
  obtain ⟨k,lo,hi⟩ := q
  rw [Int.sub_mul,Int.sub_mul] at lo hi
  refine ⟨k,?_⟩
  rw [Int.sub_mul,Int.sub_mul]
  omega

/-- The error estimate on the shift digit on a terminal. -/
theorem terminal (a : Aligned u' u) (b : Aligned v' v)
    (shift : u'.pos-u.pos=v'.pos-v.pos)
    (delta : δ=(u'.angle-v'.angle)%N) :
    Close N (v.angle+δ) u.angle 10 := by
  rw [delta]
  obtain ⟨k,lo,hi⟩ := (shared a b shift).repL
  exact ⟨k,by omega,by omega⟩

/-- The relative right reading can start from a different earlier
translate whose angular value agrees with the mathematical one. -/
theorem relative (a : Aligned u' u) (b : Aligned v' v)
    (shift : u'.pos-u.pos=v'.pos-v.pos)
    (known : v.angle=F)
    (true : δ=(u.angle-F)%N) (test : ε=(u'.angle-v'.angle)%N) :
    Close N ε δ 10 := by
  rw [test,true,←known]
  exact (shared a b shift).repL.repR.mono (by decide)
end Point

/-- The actual earlier shift in the receiver frame. All unknown
nominal quantities enter with bounds of the original angular scale. -/
theorem offset {p c h w s y b β α j : Int}
    (placement : c=p+α+F) (start : j=p+s+y)
    (right : w=c+b*D+β+y)
    (dpos : 0 < D) (nsize : 0<N)
    (aSmall : 0 ≤ α ∧ α < N*D)
    (sign : -N<b ∧ b<N)
    (fine : -D<β ∧ β<D)
    (sBound : 0 ≤ s ∧ s < N*D)
    (width : h=10*(N*D)) :
    -3*h ≤ w-(j+F) ∧ w-(j+F) ≤ 3*h := by
  have pD := Int.le_of_lt dpos
  have size := Int.mul_le_mul_of_nonneg_right (show 1≤N by omega) pD
  have lo := Int.mul_le_mul_of_nonneg_right (show -N ≤ b by omega) pD
  have hi := Int.mul_le_mul_of_nonneg_right (show b ≤ N by omega) pD
  rw [Int.one_mul] at size
  rw [Int.neg_mul] at lo
  omega


variable {c : Clock} {m i : Nat} {x y t z z' : Nat → Int}

theorem negate (c : Clock) (x : Nat → Int) (m : Nat) :
    val c (fun i => -x i) m = -val c x m := by
  induction m with
  | zero => simp [val]
  | succ m ih =>
    rw [val,val,ih,Int.neg_mul]
    omega

/-- A sufficient single-digit tolerance. The wider tolerance in the
construction is available even for a calculation using two such bounds. -/
def budget (c : Clock) (m : Nat) := 200 + 7*c.lost m + 7

theorem terminal_digit (ct : Canonical c t m) (cz : Canonical c z m)
    (left : Signed c x m) (right : Signed c y m)
    (near : Close (c.w m) (val c t m + val c z m)
               (val c x m + val c y m) 200)
    (room : 200 + 7*c.lost m < c.b 0) (im : i < m) :
    Close (c.b i) (t i+z i-x i) (y i) (budget c m) := by
  let p := [x,y,fun i => -z i]
  have all : ∀ f, f ∈ p → Signed c f m := by
    intro f h
    simp [p] at h
    rcases h with h | h | h
    · exact h.symm ▸ left
    · exact h.symm ▸ right
    · exact h.symm ▸ (GSH.Mix.Fine.canonical_signed cz).neg
  have base : Close (c.w m) (val c t m) ((p.map fun f => val c f m).sum) 200 := by
    simp only [p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,negate,Int.add_zero]
    obtain ⟨w,lo,hi⟩ := near
    exact ⟨w,by omega,by omega⟩
  have hit := GSH.Mix.Fine.coarse_six p (by simp [p]) all ct base room im
  simp only [p,merge,Int.add_zero] at hit
  obtain ⟨w,lo,hi⟩ := hit
  unfold budget
  exact ⟨w,by omega,by omega⟩

/-- Earlier competition: the guard test sees the sum of the actual
earlier left contribution, right contribution and the receiver's digit
of the putative difference. The total is taken within this digit only. -/
theorem earlier_digit (ct : Canonical c t m) (cz : Canonical c z m)
    (cz' : Canonical c z' m) (left : Signed c x m) (right : Signed c y m)
    (near : Close (c.w m) (val c t m) (val c x m + val c y m) 110)
    (delta : Close (c.w m) (val c z' m) (val c z m) 10)
    (room : 200 + 7*c.lost m < c.b 0) (im : i < m) :
    Close (c.b i) (t i+z i) (x i+(y i+z' i)) (2*budget c m) := by
  have a := GSH.Mix.Fine.coarse_pair left right ct near (by omega) im
  have b := GSH.Mix.Fine.coarse_digit cz' cz delta.symm (by omega) im
  rw [←Int.add_assoc]
  apply (a.add b).mono
  unfold budget
  omega

theorem tolerances (sep : Int) (lo : 0 ≤ sep) :
    3*budget c m < 1000*(c.lost m + sep + 1000) := by
  unfold budget
  have := c.lostNonneg m
  omega

end GSH.Mix.Shift

