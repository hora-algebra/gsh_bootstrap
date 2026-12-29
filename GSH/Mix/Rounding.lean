module

public import GSH.Mix.Tally

@[expose] public section

/-!
Nearest-integer lift tests at a long period (§§14–16). The definitions
allow either tie convention at a half-unit. Every place requiring a
particular lift has a strict margin.
-/

set_option autoImplicit false
namespace GSH.Mix.Rounding

variable {S d t f e n u w x y z p j r a c h Y K : Int}

def Near (S x n : Int) : Prop :=
  -S ≤ 2*(x-n*S) ∧ 2*(x-n*S) ≤ S

def Exact (S x n : Int) : Prop :=
  -S < 2*(x-n*S) ∧ 2*(x-n*S) < S

theorem Exact.near (q : Exact S x n) : Near S x n := by
  obtain ⟨lo,hi⟩ := q
  exact ⟨by omega,by omega⟩

theorem near_neighbor (p : 0 < S) (a : Near S x t) (b : Near S y f)
    (diff : x-y < S) : t ≤ f+1 := by
  obtain ⟨l,_⟩ := a
  obtain ⟨_,u⟩ := b
  by_cases ok : t ≤ f+1
  · exact ok
  · have z := Int.mul_le_mul_of_nonneg_right (show f+2 ≤ t by omega)
      (Int.le_of_lt p)
    rw [Int.add_mul] at z
    omega

theorem Near.identify (p : 0 < S) (a : Near S x t) (b : Exact S x f) :
    t=f := by
  obtain ⟨l,h⟩ := a
  obtain ⟨l',h'⟩ := b
  by_cases gt : f<t
  · have z := Int.mul_le_mul_of_nonneg_right (show f+1 ≤ t by omega) (Int.le_of_lt p)
    rw [Int.add_mul,Int.one_mul] at z
    omega
  by_cases lt : t<f
  · have z := Int.mul_le_mul_of_nonneg_right (show t+1 ≤ f by omega) (Int.le_of_lt p)
    rw [Int.add_mul,Int.one_mul] at z
    omega
  · omega

theorem two_consecutive {P : Int → Prop}
    (bounded : ∀ t f, P t → P f → t ≤ f+1) : Small P 2 := by
  by_cases existsP : ∃ n, P n
  · obtain ⟨n,yes⟩ := existsP
    by_cases smaller : P (n-1)
    · refine ⟨[n-1,n],by simp,?_⟩
      intro k ok
      have := bounded n k yes ok
      have := bounded k (n-1) ok smaller
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · refine ⟨[n,n+1],by simp,?_⟩
      intro k ok
      have := bounded n k yes ok
      have := bounded k n ok yes
      have ne : k ≠ n-1 := fun eq => smaller (eq ▸ ok)
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  · exact Small.empty fun n ok => existsP ⟨n,ok⟩

theorem two_roundings {P : Int → Prop} (p : 0 < S)
    (span : ∀ x y, P x → P y → x-y < S) :
    Small (fun n => ∃ x, P x ∧ Near S x n) 2 := by
  apply two_consecutive
  rintro t f ⟨x,hx,a⟩ ⟨y,hy,b⟩
  exact near_neighbor p a b (span x y hx hy)

/-- Adding back any full displacement turns a relative reading into
one of at most two common centers across a nominal band. -/
theorem restore (placement : c=p+a+f*S) (relative : Near S (r-c) d) :
    Near S (r-p-a) (d+f) := by
  obtain ⟨l,h⟩ := relative
  unfold Near
  rw [Int.add_mul]
  omega

theorem two_centers {P : Int → Prop} (pos : 0 < S)
    (span : ∀ x y, P x → P y → x-y < S) (p r : Int) :
    Small (fun n => ∃ a c f d, P a ∧ c=p+a+f*S ∧ Near S (r-c) d ∧ n=d+f) 2 := by
  apply two_consecutive
  rintro x y ⟨a,c,f,d,ha,ea,la,ex⟩ ⟨b,k,g,l,hb,eb,lb,ey⟩
  rw [ex,ey]
  apply near_neighbor pos (restore ea la) (restore eb lb)
  have := span b a hb ha
  omega

/-- Future-view estimate covering both the 4d large-period test and the
300Y_s small-period test. -/
theorem relative_lift (err : -K ≤ r-j-t*S ∧ r-j-t*S ≤ K)
    (nom : -h ≤ j+f*S-c ∧ j+f*S-c ≤ h)
    (long : 2*(K+h)<S) (past : f<t) :
    Exact S (r-c) (t-f) ∧ S < 2*(r-c) ∧
    -(K+h) ≤ r-c-(t-f)*S ∧ r-c-(t-f)*S ≤ K+h := by
  have pos : 0<S := by omega
  have dist := Int.mul_le_mul_of_nonneg_right (show f+1≤t by omega)
     (Int.le_of_lt pos)
  rw [Int.add_mul,Int.one_mul] at dist
  unfold Exact
  rw [Int.sub_mul]
  omega

/-- A tighter test such as §15.4 leaves a single common lift even as
the nominal displacement changes. -/
theorem strict_center (placement : c=p+a+f*S)
    (tight : -S ≤ 10*(r-c-d*S) ∧ 10*(r-c-d*S) ≤ S)
    (short : -S < 10*a ∧ 10*a < S) :
    Exact S (r-p) (d+f) := by
  unfold Exact
  rw [Int.add_mul]
  omega

theorem shifted_gap (placement : c=p+a+f*S) :
    r-(j+f*S)-d*S = r-j-(f+d)*S ∧
    c+u-(j+f*S)=p+a+u-j := by
  rw [Int.add_mul]
  omega

theorem decode_gap (physical : z=y-t*S-a) (lift : d=t-f) :
    y-d*S-a = z+f*S := by
  rw [lift,Int.sub_mul]
  omega

/-- A purported later lift cannot be at an earlier cut than the
break of its source word. -/
theorem no_later (err : -K ≤ r-j-t*S ∧ r-j-t*S ≤ K)
    (nom : -h ≤ j+f*S-c ∧ j+f*S-c ≤ h)
    (long : 2*(K+h)<S) (ends : c ≤ r) : f ≤ t := by
  by_cases ok : f ≤ t
  · exact ok
  have p : 0 ≤ S := by omega
  have dist := Int.mul_le_mul_of_nonneg_right (show t+1 ≤ f by omega) p
  rw [Int.add_mul,Int.one_mul] at dist
  omega

/-- An ordinary candidate with a small possible end gap cannot be at
the same lift as a sufficiently deep physical end. -/
theorem no_same (short : 0 ≤ r-x ∧ r-x < Y)
    (deep : r-c ≥ 10*Y) (close : -Y < x-c ∧ x-c < Y) : False := by
  omega

end GSH.Mix.Rounding

