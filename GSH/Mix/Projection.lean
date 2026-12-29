module

public import GSH.Mix.Cyclic

@[expose] public section

/-!
The projection with a deliberately omitted modulus (§10).
Q = q W, L = H_b / Q, H = H_b, N = N₁, B = H N − 1.
All congruences below allow negative representatives and all j.
-/

set_option autoImplicit false
namespace GSH.Mix.Projection
open GSH.Mix.Carry

structure Bank where
  Q : Int
  L : Int
  H : Int
  N : Int
  B : Int
  qpos : 0 < Q
  lpos : 0 < L
  npos : 10 < N
  large : N ≤ B
  mul : H = Q*L
  dropped : B = H*N-1

namespace Bank
variable (g : Bank)
  {v w b h j t n q W α β χ ξ η x y e p ℓ s r c a k u H₁ : Int}

def scale := g.L*g.N
def outer (w : Int) := (w*g.scale)%g.B
def read (w : Int) := g.outer w % g.N

theorem bottom : 0 < g.B := by have := g.npos; have := g.large; omega
theorem unit : g.Q*g.scale = g.B+1 := by
  rw [scale,←Int.mul_assoc,←g.mul,g.dropped]
  omega

theorem positive : 0 < g.scale :=
  Int.mul_pos g.lpos (by have := g.npos; omega)

theorem outerRange (w : Int) : 0 ≤ g.outer w ∧ g.outer w < g.B :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt g.bottom),Int.emod_lt_of_pos _ g.bottom⟩

theorem zero : g.outer 0 = 0 ∧ g.read 0 = 0 := by
  simp [outer,read]

theorem period (w j : Int) : g.outer (w+j*g.B) = g.outer w := by
  unfold outer
  rw [Int.add_mul,Int.mul_assoc,Int.mul_comm g.B,←Int.mul_assoc,Int.add_mul_emod_self_right]

theorem unchanged (w j : Int) : g.read (w+j*g.B) = g.read w := by
  unfold read
  rw [g.period]

/-- Reduce BEFORE comparing the low digits. -/
theorem outer_step (eq : w=v+g.Q*h+b+j*g.B) :
    g.outer w = (g.outer v + h + b*g.scale)%g.B := by
  have qh : g.Q*h*g.scale = h + h*g.B := by
    rw [Int.mul_comm g.Q,Int.mul_assoc,g.unit,Int.mul_add,Int.mul_one,Int.add_comm]
  rw [eq,g.period]
  unfold outer
  rw [Int.add_mul,Int.add_mul,qh,Int.add_assoc (v*g.scale%g.B),
      Int.emod_add_emod]
  have identity : v*g.scale + (h+h*g.B) + b*g.scale =
      v*g.scale + (h+b*g.scale) + h*g.B := by omega
  rw [identity,Int.add_mul_emod_self_right]

def carry (v h b : Int) := (g.outer v + h + b*g.scale)/g.B

theorem read_step (eq : w=v+g.Q*h+b+j*g.B) :
    g.read w = (g.read v + h + g.carry v h b)%g.N := by
  let a := g.outer v + h + b*g.scale
  have step : g.outer w = a%g.B := g.outer_step eq
  have prod : g.B*g.carry v h b = g.carry v h b * g.H * g.N - g.carry v h b := by
    rw [Int.mul_comm,g.dropped,Int.mul_sub,Int.mul_one,←Int.mul_assoc]
  have div : g.B*g.carry v h b + a%g.B = a := Int.mul_ediv_add_emod a g.B
  have rewrite_scale : b*g.scale = b*g.L*g.N := (Int.mul_assoc ..).symm
  have exactValue : g.outer w = (g.outer v + h + g.carry v h b) +
      (b*g.L - g.carry v h b*g.H)*g.N := by
    rw [Int.sub_mul]
    change g.B*g.carry v h b + a%g.B = g.outer v + h + b*g.scale at div
    omega
  unfold read
  rw [exactValue, Int.add_mul_emod_self_right, Int.add_assoc (g.outer v % g.N),
      Int.emod_add_emod,Int.add_assoc]

theorem carry_bound {d f : Int} (dB : d ≤ g.B)
    (low : -(d*g.Q) ≤ b) (high : b ≤ d*g.Q)
    (small : -(f*g.B) ≤ h) (large : h ≤ f*g.B) :
    -(d+f+1) ≤ g.carry v h b ∧ g.carry v h b ≤ d+f+1 := by
  have p := Int.le_of_lt g.positive
  have lo := Int.mul_le_mul_of_nonneg_right low p
  have hi := Int.mul_le_mul_of_nonneg_right high p
  rw [Int.neg_mul,Int.mul_assoc,g.unit,Int.mul_add,Int.mul_one] at lo
  rw [Int.mul_assoc,g.unit,Int.mul_add,Int.mul_one] at hi
  obtain ⟨l,u⟩ := g.outerRange v
  unfold carry
  constructor
  · rw [Int.le_ediv_iff_mul_le g.bottom,Int.neg_mul,Int.add_mul,Int.add_mul,Int.one_mul]
    omega
  · rw [Int.ediv_le_iff_le_mul g.bottom,Int.add_mul,Int.add_mul,Int.one_mul]
    omega

theorem projection {d f : Int} (eq : w=v+g.Q*h+b+j*g.B) (dB : d ≤ g.B)
    (low : -(d*g.Q) ≤ b) (high : b ≤ d*g.Q)
    (small : -(f*g.B) ≤ h) (large : h ≤ f*g.B) :
    Close g.N (g.read w) (g.read v + h) (d+f+1) := by
  obtain ⟨lo,hi⟩ := g.carry_bound (v := v) dB low high small large
  rw [g.read_step eq]
  exact (Close.near (by omega) (by omega)).repL


def compensator (b : Int) := -(g.L*b)

theorem compensator_range (lo : -g.Q < b) (hi : b < 0) :
    0 < g.compensator b ∧ g.compensator b < g.H := by
  have h1 := Int.mul_lt_mul_of_pos_right lo g.lpos
  have h2 := Int.mul_lt_mul_of_pos_right hi g.lpos
  rw [Int.neg_mul] at h1
  rw [Int.zero_mul] at h2
  rw [compensator,Int.mul_comm g.L,g.mul]
  omega

theorem cancel (b : Int) :
    g.Q*(g.compensator b * g.N)+b = (-b)*g.B := by
  have f := g.unit
  unfold scale at f
  unfold compensator
  calc
    _ = -(b*(g.Q*(g.L*g.N)))+b := by grind
    _ = (-b)*g.B := by rw [f,Int.neg_mul,Int.mul_add,Int.mul_one]; omega

/-- Exact physical shift from the long left age. -/
theorem placement (units : g.Q=q*W)
    (place : p+a+e=ℓ+q*x+χ) (age : x=ξ+W*h+j*(W*g.B)) :
    e = g.Q*h+(q*ξ+χ-(p-ℓ+a))+(q*j*W)*g.B := by
  rw [units]
  rw [age] at place
  grind

/-- The plain shift preserves the entire projection. There is no
integer reduction of the compensating digit. -/
theorem plain_left (units : g.Q=q*W) (place : p+a+e=ℓ+q*x+χ)
    (age : x=ξ+W*(g.compensator (q*ξ+χ-(p-ℓ+a))*g.N)+j*(W*g.B)) :
    (∃ i, e=i*g.B) ∧ (∀ v, g.read (v+e)=g.read v) := by
  have h := g.placement units place age
  rw [g.cancel,←Int.add_mul] at h
  refine ⟨⟨_,h⟩,?_⟩
  intro v
  rw [h,g.unchanged]

/-- Plain or unshifted contact. The actual displacement is used and
the two projection origins need not be aligned copies. -/
theorem unshifted (left : c=p+a+e) (period : e=j*g.B)
    (small : -(2*g.Q) ≤ a-(s-p) ∧ a-(s-p) ≤ 2*g.Q) :
    Close g.N (g.read (r-s)) (g.read (r-c)) 5 := by
  have pB := g.bottom
  have size := g.large
  have num := g.npos
  have eq : r-s = (r-c)+g.Q*0+(a-(s-p))+j*g.B := by rw [Int.mul_zero]; omega
  have out := g.projection (f := 0) eq (by omega) small.1 small.2
     (by rw [Int.zero_mul]; omega) (by rw [Int.zero_mul]; omega)
  rw [Int.add_zero] at out
  exact out.mono (by decide)

/-- The displacement part seen on an informed left. This relation
uses only a checked left digit value, without right consistency. -/
theorem informed_equation (units : g.Q=q*W)
    (left : c=p+a+e) (place : p+a+e=ℓ+q*x+χ)
    (age : x=ξ+W*α+j*(W*g.B)) :
    r-s = (r-c)+g.Q*α+(q*ξ+χ-(s-ℓ))+(q*j*W)*g.B := by
  have h := g.placement units place age
  omega

/-- The signed formula (10.9). -/
theorem informed (units : g.Q=q*W)
    (left : c=p+a+e) (place : p+a+e=ℓ+q*x+χ)
    (age : x=ξ+W*α+j*(W*g.B))
    (a1 : -g.N < α ∧ α < g.N)
    (small : -(2*g.Q) ≤ q*ξ+χ-(s-ℓ) ∧ q*ξ+χ-(s-ℓ) ≤ 2*g.Q) :
    Close g.N (g.read (r-s)) (g.read (r-c)+α) 5 := by
  have size := g.large
  have num := g.npos
  have eq := g.informed_equation (r := r) (s := s) units left place age
  have out := g.projection (f := 1) eq (by omega) small.1 small.2
     (by omega) (by omega)
  exact out.mono (by decide)

/-- A short distance from the terminal removes the unseen suffix:
the address at the origin is close to the true left address. -/
theorem terminal (eq : r-s = (r-c)+g.Q*α+b+j*g.B)
    (a1 : -g.N < α ∧ α < g.N)
    (small : -(3*g.Q) ≤ r-c+b ∧ r-c+b ≤ 3*g.Q) :
    Close g.N (g.read (r-s)) α 5 := by
  have size := g.large
  have num := g.npos
  have newEq : r-s=0+g.Q*α+(r-c+b)+j*g.B := by omega
  have out := g.projection (f := 1) newEq (by omega) small.1 small.2
     (by omega) (by omega)
  rwa [g.zero.2,Int.zero_add] at out

/-- Low mismatched tags on a genuine informed angular agreement.
A multiple of the entire period is allowed in the exponent n. -/
theorem informed_pair (units : g.Q=q*W)
    (word : w=q*n+t)
    (ages : n=ξ+η+W*(α+β+H₁*g.N)+j*(W*g.B))
    (low : -g.N < α ∧ α < g.N) (high : -g.N < β ∧ β < g.N)
    (h0 : -g.H < H₁ ∧ H₁ < g.H)
    (small : -(3*g.Q) ≤ q*(ξ+η)+t ∧ q*(ξ+η)+t ≤ 3*g.Q) :
    Close g.N (g.read w) (α+β) 10 := by
  have eq : w=0+g.Q*(α+β+H₁*g.N)+(q*(ξ+η)+t)+(q*j*W)*g.B := by
    rw [word,ages,units]
    grind
  have size := g.large
  have num := g.npos
  have pos : 0 < g.N := by omega
  have up := Int.mul_lt_mul_of_pos_right h0.2 pos
  have dn := Int.mul_lt_mul_of_pos_right h0.1 pos
  rw [Int.neg_mul] at dn
  have value := g.dropped
  have out := g.projection (f := 3) eq (by omega) small.1 small.2
     (by omega) (by omega)
  rw [g.zero.2,Int.zero_add] at out
  have hl : Close g.N (α+β+H₁*g.N) (α+β) 0 := (Close.refl _ _).offset _
  exact (out.trans hl).mono (by decide)


/-- The only transfers requested of the low digits on a genuine
agreement. Numbers at least five away from both ends need not be named. -/
structure SameEnds (N x y : Int) : Prop where
  xl : 0 ≤ x
  xh : x < N
  yl : 0 ≤ y
  yh : y < N
  lower : ∀ i, 0 ≤ i → i ≤ 5 → (i ≤ x ↔ i ≤ y)
  upper : ∀ i, 0 ≤ i → i ≤ 5 → (N-i ≤ x ↔ N-i ≤ y)

theorem SameEnds.compare {N : Int} (p : 10 < N) (a : SameEnds N x y) (d j : Int)
    (lo : -5 ≤ j) (hi : j ≤ 5) : (d*N-j ≤ x ↔ d*N-j ≤ y) := by
  have xl := a.xl
  have xh := a.xh
  have yl := a.yl
  have yh := a.yh
  by_cases b : d=0
  · rw [b,Int.zero_mul,Int.zero_sub]
    by_cases e : 0 ≤ -j
    · exact a.lower _ e (by omega)
    · omega
  by_cases u : d=1
  · rw [u,Int.one_mul]
    by_cases e : 0 ≤ j
    · exact a.upper _ e hi
    · omega
  by_cases neg : d<0
  · have low := Int.mul_le_mul_of_nonneg_right (show d ≤ -1 by omega)
      (show 0 ≤ N by omega)
    rw [Int.neg_mul,Int.one_mul] at low
    omega
  · have high := Int.mul_le_mul_of_nonneg_right (show 2 ≤ d by omega)
      (show 0 ≤ N by omega)
    omega

/-- A comparison on the full truncated digit is just a test near one
of the ends of its low prefix, even for a negative supplement. -/
theorem threshold (d j x : Int) :
    j ≤ (d*g.N+x)/g.B ↔ (j*g.H-d)*g.N-j ≤ x := by
  rw [Int.le_ediv_iff_mul_le g.bottom,g.dropped,Int.mul_sub,Int.mul_one,
      ←Int.mul_assoc,Int.sub_mul]
  omega

theorem sameQuotient (a : SameEnds g.N x y) (d : Int)
    (bound : -4 ≤ (d*g.N+x)/g.B ∧ (d*g.N+x)/g.B ≤ 4) :
    (d*g.N+y)/g.B = (d*g.N+x)/g.B := by
  have same : ∀ i, -5 ≤ i → i ≤ 5 →
      (i ≤ (d*g.N+x)/g.B ↔ i ≤ (d*g.N+y)/g.B) := by
    intro i lo hi
    rw [g.threshold,g.threshold]
    exact a.compare g.npos _ i lo hi
  let k := (d*g.N+x)/g.B
  have lower := same k (by unfold k; omega) (by unfold k; omega)
  have upper := same (k+1) (by unfold k; omega) (by unfold k; omega)
  dsimp [k] at lower upper
  omega

theorem exact_active (eq : w = g.Q*h+b+j*g.B)
    (decomp : h=H₁*g.N+x)
    (main : 0 ≤ h ∧ h < g.B)
    (small : -(2*g.Q) ≤ b ∧ b ≤ 2*g.Q) :
    ∃ k, -4 ≤ k ∧ k ≤ 4 ∧
      g.read w = (x+k)%g.N ∧
      ∀ y, SameEnds g.N x y → ((H₁+b*g.L)*g.N+y)/g.B = k := by
  let d := H₁+b*g.L
  let k := g.carry 0 h b
  have size := g.large
  have num := g.npos
  have kspan : -4 ≤ k ∧ k ≤ 4 :=
    g.carry_bound (f := 1) (by omega) small.1 small.2 (by omega) (by omega)
  have kform : k=(d*g.N+x)/g.B := by
    unfold k d carry
    rw [g.zero.1,decomp,scale,Int.add_mul,←Int.mul_assoc b g.L g.N]
    congr 1
    omega
  refine ⟨k,kspan.1,kspan.2,?_,?_⟩
  · have start := g.read_step (v := 0) (w := w) (h := h) (b := b) (j := j)
      (by omega)
    rw [g.zero.2,Int.zero_add] at start
    rw [start,show h + g.carry 0 h b = x+k+H₁*g.N by unfold k; omega,
        Int.add_mul_emod_self_right]
  · intro y ends
    rw [kform]
    exact g.sameQuotient ends d (kform ▸ kspan)

/-- Reduction of q*n+Δ plus arbitrary complete padding into the input
of exact_active. The count n itself can be negative here. -/
theorem count_form {P z : Int} (units : g.Q=q*W) (multiple : W*g.B ∣ P)
    (eq : w=q*n+t+z*(q*P)) :
    ∃ j, w=g.Q*((n/W)%g.B)+(q*(n%W)+t)+j*g.B := by
  obtain ⟨s,hs⟩ := multiple
  refine ⟨q*W*((n/W)/g.B)+z*q*W*s,?_⟩
  have e1 : n=W*(n/W)+n%W := (Int.mul_ediv_add_emod n W).symm
  have e2 : n/W=g.B*((n/W)/g.B)+(n/W)%g.B :=
    (Int.mul_ediv_add_emod (n/W) g.B).symm
  rw [eq,hs,units]
  conv =>
    lhs
    rw [e1,e2]
  grind

end Bank
end GSH.Mix.Projection

