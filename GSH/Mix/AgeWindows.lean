module

public import GSH.Mix.Backup
public import GSH.Mix.Placement

@[expose] public section

/-!
Ages used by the count gate on the structural line. This estimate only
needs the looser endpoint bounds from §13.6; the first break may be on
either side of the aligned right endpoint. Whole pads may later be
removed exactly from the observed count.
-/

set_option autoImplicit false
namespace GSH.Mix.Windows
open GSH.Mix.Gates GSH.Mix.Carry GSH.Mix.Mixed GSH.Mix.Rounding

variable {q p a c ℓ j r w x y n r₀ Δ Y Y₀ : Int}

structure Bounds (ℓ j r r₀ q Δ n : Int) : Prop where
  period : 0<q
  scale : q≤Δ
  left : -6*Δ≤ℓ-j ∧ ℓ-j≤6*Δ
  right : -Δ≤r-r₀ ∧ r-r₀≤Δ
  aligned : r₀-ℓ=q*n

def star (r j q : Int) := (r-j)/q

theorem Bounds.observed (b : Bounds ℓ j r r₀ q Δ n) :
    -7*Δ≤star r j q-n ∧ star r j q-n≤7*Δ := by
  have old : (r₀-ℓ)/q=n := by
    have pq := b.period
    rw [b.aligned,Int.mul_ediv_cancel_left _ (Int.ne_of_gt pq)]
  have h := b.left
  have k := b.right
  have low := divide_small b.period (u:=r-j) (v:=r₀-ℓ)
    (k:=7*Δ) (by omega) (by omega)
  rw [old] at low
  unfold star
  omega

theorem terminal (pq : 0<q) (origin : -6*Δ≤ℓ-j ∧ ℓ-j≤6*Δ)
    (ends : 0≤r-c ∧ r-c≤Δ) (age : x=star c ℓ q) :
    -7*Δ≤star r j q-x ∧ star r j q-x≤7*Δ := by
  have low := divide_small pq (u:=r-j) (v:=c-ℓ) (k:=7*Δ) (by omega) (by omega)
  unfold star at *
  omega

theorem through_pads {P z : Int} (b : Bounds ℓ j r r₀ q Δ n)
    (ages : n=x+y+z*P) :
    -7*Δ≤star r j q-z*P-x-y ∧ star r j q-z*P-x-y≤7*Δ := by
  have := b.observed
  omega

/-- The ordinary prohibition may be triggered by a phase seen only
after the cut. All that matters on an unshifted contact is the
bounded difference of origins. -/
theorem compare (pq : 0<q) (short : -Δ≤c-j ∧ c-j≤Δ) :
    -Δ≤star r c q-star r j q ∧ star r c q-star r j q≤Δ :=
  divide_small pq (by omega) (by omega)

structure Extra (ℓ c r₀ q Δ n x y : Int) : Prop where
  start : ℓ≤c+q
  small : c-ℓ≤8*Δ
  last : c≤r₀
  age : x=star c ℓ q
  pair : x+y=n

theorem Bounds.ages (b : Bounds ℓ j r r₀ q Δ n)
    (a : Extra ℓ c r₀ q Δ n x y) :
    -1≤x ∧ x≤8*Δ ∧ 0≤y ∧ -8*Δ≤y-n ∧ y-n≤8*Δ := by
  have pq := b.period
  have enough := b.scale
  have start := a.start
  have size := a.small
  have stop := a.last
  have age := a.age
  have pair := a.pair
  have old := b.aligned
  have lo : -1≤x := by
    rw [age,star,Int.le_ediv_iff_mul_le pq,Int.neg_mul,Int.one_mul]
    omega
  have up : x≤n := by
    rw [age,star,Int.ediv_le_iff_le_mul pq,Int.mul_comm n q]
    omega
  have low := divide_small pq (u:=c-ℓ) (v:=0) (k:=8*Δ) (by omega) (by omega)
  rw [Int.zero_ediv] at low
  unfold star at age
  omega

theorem Bounds.backup {c' Z P₀ : Int} (b : Bounds ℓ j r r₀ q Δ n)
    (a : Extra ℓ c' r₀ q Δ n x y)
    (other : -Δ≤c-j ∧ c-j≤Δ)
    (room : 1000*Δ≤Y₀) (ageRoom : Y₀≤Z)
    (upper : n≤1002*P₀) (pos : 0<P₀) :
    -1≤x ∧ x≤Z ∧ 0≤y ∧ y≤1500*P₀ ∧
      -Y₀<y-n ∧ y-n<Y₀ ∧ -Y₀<y-star r c q ∧ y-star r c q<Y₀ := by
  have aa := b.ages a
  have q := b.period
  have z := b.scale
  have obs := b.observed
  have cmp := compare (r:=r) q other
  have := a.pair
  omega

theorem Contact.unshifted {line : Line} {f g : Nat → Int} {α β : Int}
    (u : line.Contact p c 0 f g α β) (pq : 0<q) (short : line.K+3*line.H≤Δ) :
    -Δ≤star r c q-star r (line.j p) q ∧ star r c q-star r (line.j p) q≤Δ := by
  have := u.distance_to_j
  exact compare pq (by omega)

theorem Contact.positive_test {line : Line} {f g : Nat → Int} {α β t e d : Int}
    (u : line.Contact p c (e*line.S) f g α β)
    (data : line.Test p c t e r d Y)
    (size : 5000*Y<line.S) :
    0<d ∧ line.S<2*(r-c) ∧ -line.S≤10*(r-c-d*line.S) ∧
      10*(r-c-d*line.S)≤line.S := by
  have := u.identify data rfl
  omega

end GSH.Mix.Windows
