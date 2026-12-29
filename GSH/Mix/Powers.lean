module

public import GSH.Mix.Addresses

@[expose] public section

/-!
A power-of-ten realization of the separated three-sum support required
by the address lemmas. The order need not be a multiple of the scale.
-/

set_option autoImplicit false
namespace GSH.Mix.Addresses

open GSH.Mix.Carry
variable {A : Type} {i j : Nat} {s d M U u v : Int}

theorem power_mono (le : i ≤ j) : (10 : Int)^i ≤ 10^j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    exact this ▸ Int.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · exact eq ▸ Int.le_refl _
    have h := ih (by omega)
    have p : 0 < (10:Int)^j := Int.pow_pos (by decide)
    rw [Int.pow_succ]
    omega

theorem split_power (i j : Nat) :
    ∃ k r : Int, (10 : Int)^j = k*(10*10^i) + r ∧ 0 ≤ r ∧ r ≤ 10^i ∧
        (i ≠ j → 10*r ≤ 10^i) := by
  have pos : 0 < (10:Int)^i := Int.pow_pos (by decide)
  by_cases lt : i<j
  · let d := j - (i+1)
    have eq : j = d + (i+1) := by unfold d; omega
    refine ⟨10^d,0,?_,by omega,by omega,by omega⟩
    rw [eq, Int.pow_add,Int.pow_succ,Int.add_zero,Int.mul_comm 10]
  · have pos' : 0 < (10:Int)^j := Int.pow_pos (by decide)
    refine ⟨0,10^j,by simp,by omega,power_mono (by omega),?_⟩
    intro ne
    have h : (10:Int)^(j+1) ≤ 10^i := power_mono (by omega)
    rw [Int.pow_succ] at h
    omega

def code (rank : A → Nat) (x : A) : Int := 10 ^ rank x

theorem split_option {rank : A → Nat} (inj : ∀ x y, rank x=rank y → x=y)
    (x : A) (j : Option A) :
    ∃ k r : Int, value (code rank) j = k*(10*code rank x)+r ∧
      0 ≤ r ∧ r ≤ code rank x ∧ (some x ≠ j → 10*r ≤ code rank x) := by
  cases j with
  | none =>
    have pos : 0 < code rank x := Int.pow_pos (by decide)
    exact ⟨0,0,by simp [value],by omega,by omega,by omega⟩
  | some y =>
    obtain ⟨k,r,eq,lo,hi,strict⟩ := split_power (rank x) (rank y)
    exact ⟨k,r,eq,lo,hi,fun neq =>
      strict (fun eq => neq (congrArg some (inj x y eq)))⟩

theorem exact_support {rank : A → Nat} (inj : ∀ x y, rank x=rank y → x=y)
    (x : A) (a b i j k : Option A)
    (eq : code rank x + value (code rank) a + value (code rank) b =
          value (code rank) i + value (code rank) j + value (code rank) k) :
    some x=i ∨ some x=j ∨ some x=k := by
  by_cases ei : some x=i
  · exact Or.inl ei
  by_cases ej : some x=j
  · exact Or.inr (Or.inl ej)
  by_cases ek : some x=k
  · exact Or.inr (Or.inr ek)
  have pos : 0 < code rank x := Int.pow_pos (by decide)
  obtain ⟨ka,ra,ha,al,au,_⟩ := split_option inj x a
  obtain ⟨kb,rb,hb,bl,bu,_⟩ := split_option inj x b
  obtain ⟨ki,ri,hi,il,_,ib⟩ := split_option inj x i
  obtain ⟨kj,rj,hj,jl,_,jb⟩ := split_option inj x j
  obtain ⟨kk,rk,hk,kl,_,kb'⟩ := split_option inj x k
  have li := ib ei
  have lj := jb ej
  have lk := kb' ek
  have p10 : 0 ≤ 10 * code rank x := by omega
  have gt : ka+kb < ki+kj+kk := by
    by_cases bad : ki+kj+kk ≤ ka+kb
    · have mul := Int.mul_le_mul_of_nonneg_right bad p10
      simp only [Int.add_mul] at mul
      omega
    · omega
  have mul := Int.mul_le_mul_of_nonneg_right (show ka+kb+1 ≤ ki+kj+kk by omega) p10
  simp only [Int.add_mul,Int.one_mul] at mul
  omega

theorem scaled_unique (zero : 0 ≤ d) (gap : d < s)
    (cap : 0 < U) (space : 10*(s*U) ≤ M)
    (x : 0 ≤ u ∧ u ≤ 3*U) (y : 0 ≤ v ∧ v ≤ 3*U)
    (cl : Close M (s*u) (s*v) d) : u=v := by
  have spos : 0 ≤ s := by omega
  have top := Int.mul_le_mul_of_nonneg_left (show 1 ≤ U by omega) spos
  rw [Int.mul_one] at top
  have lx := Int.mul_nonneg spos x.1
  have ux := Int.mul_le_mul_of_nonneg_left x.2 spos
  have ly := Int.mul_nonneg spos y.1
  have uy := Int.mul_le_mul_of_nonneg_left y.2 spos
  rw [←Int.mul_assoc,Int.mul_comm s 3,Int.mul_assoc] at ux uy
  have p : 0 ≤ M := by omega
  obtain ⟨k,lo,hi⟩ := cl
  have kz : k=0 := by
    by_cases pos : 0<k
    · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) p
      rw [Int.one_mul] at h
      omega
    by_cases neg : k<0
    · have h := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) p
      rw [Int.neg_mul,Int.one_mul] at h
      omega
    · omega
  rw [kz,Int.zero_mul] at lo hi
  by_cases lt : u<v
  · have h := Int.mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) spos
    rw [Int.mul_add,Int.mul_one] at h
    omega
  by_cases gt : v<u
  · have h := Int.mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega) spos
    rw [Int.mul_add,Int.mul_one] at h
    omega
  · omega


theorem scaled_option (s : Int) (rank : A → Nat) (i : Option A) :
    value (fun x => s*code rank x) i = s*value (code rank) i := by
  cases i <;> simp [value]

theorem code_bound {rank : A → Nat} {n : Nat} (fin : ∀ x, rank x ≤ n)
    (i : Option A) : 0 ≤ value (code rank) i ∧ value (code rank) i ≤ 10^n := by
  cases i with
  | none => exact ⟨Int.le_refl _,Int.pow_nonneg (by decide)⟩
  | some x => exact ⟨Int.pow_nonneg (by decide),power_mono (fin x)⟩

/-- Scale s is larger than the requested separation d. In particular the
unused blank address is separated from every actual address as well. -/
def powers {n : Nat} (rank : A → Nat) (inj : ∀ x y, rank x=rank y → x=y)
    (fin : ∀ x, rank x ≤ n) (zero : 0 ≤ d) (gap : d < s)
    (space : 10*(s*10^n) ≤ M) : Book A where
  addr x := s*code rank x
  order := M
  gap := d
  pos := zero
  support := by
    intro x a b i j k cl
    simp only [scaled_option,←Int.mul_add] at cl
    apply exact_support inj x a b i j k
    apply scaled_unique zero gap (Int.pow_pos (by decide)) space _ _ cl
    · have cx : 0 ≤ code rank x ∧ code rank x ≤ 10^n := code_bound fin (some x)
      have ca := code_bound fin a
      have cb := code_bound fin b
      omega
    · have ci := code_bound fin i
      have cj := code_bound fin j
      have ck := code_bound fin k
      omega
end GSH.Mix.Addresses

