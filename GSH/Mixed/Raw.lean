module

public import GSH.Mixed.Regions
public import GSH.Avoider.High

@[expose] public section

/-!
Raw barriers from maximal words of period at most d. All data
are intrinsic to the entire raw word. The hard decision and
alignment are separate parameters of the application, as is the
top count. The argument uses only the two floor bounds on the
top and period overlap.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

structure Raw (α : Type) (g : RawScale) where
  letter : α
  positive : 0 < g.turns
  top : Nat → Nat
  lower : ∀ n, top n*g.base ≤ n
  upper : ∀ n, n < (top n+2)*g.base
  phase : Nat → Line α → Nat
  hard : Word α → Nat → Nat → Prop

variable {α : Type} {g : RawScale} {w : Word α} {q t l r u v : Nat}
  {f h : Line α} {A B : Barrier}

namespace Raw
variable (R : Raw α g)

def first (f : Line α) (q l : Nat) := l+(((R.phase q f : Int)-l)%q).toNat

def count (f : Line α) (q l r : Nat) := (r-R.first f q l)/q

structure Support (w : Word α) (l r q : Nat) (f : Line α) : Prop where
  left : l ≤ r
  right : r ≤ w.length
  small : q ≤ g.d
  primitive : Least q f
  letters : Same l r (line R.letter w) f
  begins : 0<l → line R.letter w (l-1) ≠ f (l-1)
  ends : r<w.length → line R.letter w r ≠ f r

/-- A bulky power is always used, irrespective of whether
the operative controller marks it hard or passive. -/
def Active (w : Word α) (A : Barrier) : Prop :=
  ∃ q f, R.Support w A.lo A.hi q f ∧
    let n := R.count f q A.lo A.hi
    200 ≤ R.top n ∧ (A.bulky ↔ 1000 ≤ R.top n) ∧
      (A.bulky=false → R.hard w A.lo A.hi)

variable {R}

theorem Support.positive (one : R.Support w l r q f) : 0 < q := by
  have := one.primitive.1
  omega

theorem Support.common (a : R.Support w l r q f) (b : R.Support w u v t h)
    (overlap : max l u+2*g.d ≤ min r v) : f=h := by
  have := a.small
  have := b.small
  apply fine_wilf (l:=(max l u : Nat)) (r:=(min r v : Nat))
    a.primitive.1 b.primitive.1 a.primitive.2.1 b.primitive.2.1 (by omega)
  intro i lo hi
  exact (a.letters i (by omega) (by omega)).symm.trans (b.letters i (by omega) (by omega))

theorem Support.unique (a : R.Support w l r q f) (b : R.Support w u v t h)
    (overlap : max l u+2*g.d ≤ min r v) : f=h ∧ q=t ∧ l=u ∧ r=v := by
  have eq := a.common b overlap
  have size := Least.unique (a:=a.primitive) (b:=b.primitive) eq
  have := a.right
  have := b.right
  have := g.positive
  subst h
  refine ⟨rfl,by omega,?_,?_⟩
  · by_cases early : l<u
    · exact False.elim (b.begins (by omega) (a.letters _ (by omega) (by omega)))
    by_cases late : u<l
    · exact False.elim (a.begins (by omega) (b.letters _ (by omega) (by omega)))
    omega
  · by_cases early : r<v
    · exact False.elim (a.ends (by omega) (b.letters _ (by omega) (by omega)))
    by_cases late : v<r
    · exact False.elim (b.ends (by omega) (a.letters _ (by omega) (by omega)))
    omega

theorem Support.offset (a : R.Support w l r q f) :
    l ≤ R.first f q l ∧ R.first f q l < l+q := by
  unfold first
  have := Int.emod_lt_of_pos ((R.phase q f : Int)-l) a.primitive.1
  have := a.positive
  omega

theorem Support.retained (a : R.Support w l r q f)
    (large : 200 ≤ R.top (R.count f q l r)) :
    R.first f q l+R.count f q l r*q ≤ r ∧
    r < R.first f q l+(R.count f q l r+1)*q := by
  have := R.lower (R.count f q l r)
  have base := Nat.mul_le_mul_right g.base large
  have := g.thick
  have pos : 0 < R.count f q l r := by omega
  have right : R.first f q l ≤ r := by
    by_cases bad : r<R.first f q l
    · unfold count at pos
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt bad),Nat.zero_div] at pos
      contradiction
    omega
  unfold count
  have h := Nat.div_mul_le_self (r-R.first f q l) q
  have lt := Nat.mod_lt (r-R.first f q l) a.positive
  have eq := Nat.mod_add_div (r-R.first f q l) q
  rw [Nat.mul_comm q] at eq
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem Active.sized (a : R.Active w A) : A.Sized g w.length := by
  obtain ⟨q,f,s,large,bulky,_⟩ := a
  have full := s.retained large
  have offset := s.offset
  have := g.thick
  let n := R.count f q A.lo A.hi
  have upper := R.upper n
  have d := s.small
  have lower := Nat.le_trans (Nat.mul_le_mul_right g.base large) (R.lower n)
  have blocks := Nat.le_mul_of_pos_right n s.positive
  change R.first f q A.lo+n*q ≤ A.hi ∧ A.hi<R.first f q A.lo+(n+1)*q at full
  refine ⟨s.right,by omega,?_⟩
  intro small
  have top : R.top n < 1000 := by
    by_cases low : R.top n < 1000
    · exact low
    have := bulky.mpr (Nat.le_of_not_gt low)
    rw [small] at this
    contradiction
  have scale := Nat.mul_le_mul_right g.base (show R.top n+2 ≤ 1002 by omega)
  have room := (Nat.mul_le_mul (show n+2 ≤ 10000*g.base by omega) d)
  have := g.room
  rw [Nat.add_mul] at room
  rw [Nat.add_mul,Nat.one_mul] at full
  omega

theorem Active.overlap (a : R.Active w A) (b : R.Active w B)
    (width : max A.lo B.lo+2*g.d ≤ min A.hi B.hi) : A=B := by
  obtain ⟨q,f,s,_,bulky,_⟩ := a
  obtain ⟨t,h,z,_,other,_⟩ := b
  obtain ⟨rfl,rfl,lo,hi⟩ := s.unique z width
  rw [lo,hi] at bulky
  have same := bulky.trans other.symm
  have agree : A.bulky=B.bulky := by cases h₁ : A.bulky <;> cases h₂ : B.bulky <;> simp [h₁,h₂] at same ⊢
  cases A; cases B
  simp_all

theorem Active.same_start (a : R.Active w A) (b : R.Active w B)
    (same : A.lo=B.lo) : A=B := by
  have := a.sized.thick
  have := b.sized.thick
  have := g.thick
  exact a.overlap b (by omega)

theorem Active.ordered (a : R.Active w A) (b : R.Active w B)
    (order : A.lo<B.lo) : A.Ordered g B := by
  have := b.sized.thick
  have := g.thick
  by_cases ok : A.Ordered g B
  · exact ok
  unfold Barrier.Ordered at ok
  have eq := a.overlap b (by omega)
  subst B; omega

end Raw
end
end GSH.Mixed
