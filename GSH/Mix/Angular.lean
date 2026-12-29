module

public import GSH.Mix.Cyclic

@[expose] public section

/-!
The angular calculation at a physical cut (§§7.2,7.3,7.5,7.11).
Products with a common modulus have been written with that modulus on
the right. Positions are arbitrary integers. A common translation of the
observations drops out of the equations.
-/

set_option autoImplicit false
namespace GSH.Mix.Angular
open GSH.Mix.Carry

def Ordinary (D x : Int) : Prop := 0 ≤ x ∧ x < D
def Signed (D x : Int) : Prop := -D < x ∧ x < D
def Bit (x : Int) : Prop := x = 0 ∨ x = 1

variable {D d N p z z' c c' a b b' t r η η' η₀ α β β' C ε j R M : Int}

theorem Ordinary.unique {t' r' : Int} (u : Ordinary D r) (v : Ordinary D r')
    (eq : t * D + r = t' * D + r') : t = t' ∧ r = r' := by
  obtain ⟨lo,hi⟩ := u
  obtain ⟨lo',hi'⟩ := v
  have p : D ≠ 0 := by omega
  have dd := congrArg (fun x => x / D) eq
  rw [Int.add_comm,Int.add_mul_ediv_right _ _ p,Int.ediv_eq_zero_of_lt lo hi,
      Int.add_comm (t' * D),Int.add_mul_ediv_right _ _ p,
      Int.ediv_eq_zero_of_lt lo' hi'] at dd
  have same : t=t' := by omega
  rw [same] at eq
  exact ⟨same,by omega⟩

theorem Ordinary.join {u U : Int} (a : Ordinary U u) (x : Ordinary D r) :
    Ordinary (U*D) (u*D+r) := by
  obtain ⟨lu,hu⟩ := a
  obtain ⟨lx,hx⟩ := x
  have p : 0 ≤ D := by omega
  have lo := Int.mul_nonneg lu p
  have hi := Int.mul_le_mul_of_nonneg_right (show u ≤ U-1 by omega) p
  rw [Int.sub_mul,Int.one_mul] at hi
  exact ⟨by omega,by omega⟩

theorem Signed.join {u U : Int} (a : Signed U u) (x : Signed D r) :
    Signed (U*D) (u*D+r) := by
  obtain ⟨lu,hu⟩ := a
  obtain ⟨lx,hx⟩ := x
  have p : 0 ≤ D := by omega
  have lo := Int.mul_le_mul_of_nonneg_right (show -U+1 ≤ u by omega) p
  have hi := Int.mul_le_mul_of_nonneg_right (show u ≤ U-1 by omega) p
  rw [Int.add_mul,Int.one_mul,Int.neg_mul] at lo
  rw [Int.sub_mul,Int.one_mul] at hi
  exact ⟨by omega,by omega⟩

theorem Ordinary.split (p : 0 < D) (a : Ordinary (N*D) r) :
    Ordinary N (r/D) ∧ Ordinary D (r%D) ∧ (r/D)*D+r%D=r := by
  obtain ⟨lo,hi⟩ := a
  refine ⟨⟨Int.ediv_nonneg lo (Int.le_of_lt p),Int.ediv_lt_of_lt_mul p hi⟩,
          ⟨Int.emod_nonneg _ (Int.ne_of_gt p),Int.emod_lt_of_pos _ p⟩,?_⟩
  rw [Int.mul_comm,Int.mul_ediv_add_emod]

/-- The underlying tile of the origin. In ordinary mode the main
length bounds the possible origin, and in extra mode the origin is right
at z. -/
structure Actual (D N p z η₀ t r : Int) : Prop where
  rem : Ordinary D r
  angle : Ordinary N t
  bit : Bit η₀
  eq : t * D + r = z - 1 - p + η₀ * D
  extra : η₀ = 1 → p = z

/-- The two arms at an arbitrary cut, before imposing agreement tests. -/
structure Arms (D p z' c η a b α β : Int) : Prop where
  lb : Ordinary D α
  rb : Signed D β
  bit : Bit η
  left : c = p + a * D + α
  right : b * D + β = z' - 1 - c + η * D

/-- The exact agreement checks at the two scales. -/
structure Matches (D N η a b α β : Int) : Prop where
  angle : Ordinary N (a+b)
  rem : Ordinary D (α+β)
  extra : η = 1 → a+b = 0 ∧ α+β = D-1

/-- A proposed tile contains the origin in the indicated mode. The
existence of the extra position in mode one is a separate tile test. -/
def Covers (D N p z η : Int) : Prop :=
  (η=0 ∧ z-N*D ≤ p ∧ p < z) ∨ (η=1 ∧ p=z)

theorem Actual.covers (u : Actual D N p z η₀ t r) : Covers D N p z η₀ := by
  rcases u.bit with mode | mode
  · have eq := u.eq
    rw [mode,Int.zero_mul] at eq
    obtain ⟨lo,hi⟩ := u.angle.join u.rem
    exact Or.inl ⟨mode,by omega,by omega⟩
  · exact Or.inr ⟨mode,u.extra mode⟩

theorem Arms.sum (v : Arms D p z' c η a b α β) :
    (a+b)*D + (α+β) = z'-1-p+η*D := by
  have := v.left
  have := v.right
  rw [Int.add_mul]
  omega

theorem Arms.covers (v : Arms D p z' c η a b α β) (w : Matches D N η a b α β) :
    Covers D N p z' η := by
  have eq := v.sum
  rcases v.bit with mode | mode
  · rw [mode,Int.zero_mul] at eq
    obtain ⟨lo,hi⟩ := w.angle.join w.rem
    exact Or.inl ⟨mode,by omega,by omega⟩
  · obtain ⟨angle,rem⟩ := w.extra mode
    rw [mode,angle,rem,Int.zero_mul,Int.one_mul] at eq
    exact Or.inr ⟨mode,by omega⟩

/-- The set-theoretic tile assumption is only that two tested tiles
covering p cannot have different ordinary endpoints. -/
theorem agreement (u : Actual D N p z η₀ t r)
    (v : Arms D p z' c η a b α β) (w : Matches D N η a b α β)
    (unique : Covers D N p z' η → z=z') :
    z=z' ∧ η₀=η ∧ t=a+b ∧ r=α+β ∧ r-α=β ∧ p+t*D+r = c+b*D+β := by
  have same := unique (v.covers w)
  have mode : η₀=η := by
    rcases u.covers with h | h <;> rcases v.covers w with k | k <;> omega
  have eq := v.sum
  rw [←same,←mode,←u.eq] at eq
  obtain ⟨ht,hr⟩ := u.rem.unique w.rem eq.symm
  refine ⟨same,mode,ht,hr,by omega,?_⟩
  rw [ht,Int.add_mul,hr,v.left]
  omega

/-- With the true tile every decomposition of the ordinary sums obeys
the additional extreme checks. -/
theorem available (u : Actual D N p z η₀ t r)
    (left : c=p+a*D+α) (la : Ordinary D α)
    (ht : t=a+b) (hr : r=α+β) :
    Arms D p z c η₀ a b α β ∧ Matches D N η₀ a b α β := by
  have eq := u.eq
  rw [ht,hr,Int.add_mul] at eq
  obtain ⟨lr,ur⟩ := u.rem
  have rb : Signed D β := by
    obtain ⟨l,h⟩ := la
    exact ⟨by omega,by omega⟩
  refine ⟨⟨la,rb,u.bit,left,by omega⟩,⟨ht ▸ u.angle,hr ▸ u.rem,?_⟩⟩
  intro bit
  have pz := u.extra bit
  have hidden := u.eq
  rw [bit,Int.one_mul,pz] at hidden
  have d : Ordinary D (D-1) := ⟨by omega,by omega⟩
  have e : t*D+r = 0*D+(D-1) := by rw [Int.zero_mul]; omega
  obtain ⟨t0,r1⟩ := u.rem.unique d e
  omega


theorem scale_bound {u v a : Int} (p : 0 < D) (lo : u*D ≤ a*D) (hi : a*D ≤ v*D) :
    u ≤ a ∧ a ≤ v :=
  ⟨Int.le_of_mul_le_mul_right lo p,Int.le_of_mul_le_mul_right hi p⟩

/-- The carry in physical remainder units. -/
theorem floor_bound (la : Ordinary D α) (rb : Signed D β)
    (lo : -C ≤ ε) (hi : ε ≤ C) :
    let k := (α+β+ε)/D;
    -(C+3) ≤ k ∧ k ≤ C+3 := by
  obtain ⟨l,h⟩ := la
  obtain ⟨l',h'⟩ := rb
  have p : 0 < D := by omega
  have room := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ D by omega)
    (show 0 ≤ C by omega)
  rw [Int.one_mul,Int.mul_comm] at room
  let k := (α+β+ε)/D
  have q : k*D + (α+β+ε)%D = α+β+ε := by
    rw [Int.mul_comm,Int.mul_ediv_add_emod]
  have ll := Int.emod_nonneg (α+β+ε) (Int.ne_of_gt p)
  have hh := Int.emod_lt_of_pos (α+β+ε) p
  apply scale_bound p
  · rw [Int.neg_mul,Int.add_mul]
    change -(C*D+3*D) ≤ k*D
    omega
  · rw [Int.add_mul]
    change k*D ≤ C*D+3*D
    omega

/-- Exact signed relation, the quotient carry, and both usable cyclic
estimates at once. The number j of whole tile shifts is arbitrary. -/
theorem contact (u : Actual D N p z η₀ t r)
    (v : Arms D p z' c η a b α β)
    (tiles : z-z' = (j*N)*D + ε) (lo : -C ≤ ε) (hi : ε ≤ C)
    (sub : d ∣ D) :
    let k := (α+β+ε)/D;
    -(C+3) ≤ k ∧ k ≤ C+3 ∧
    t=(a+b+η₀-η+k)%N ∧ r-α=β+ε-D*k ∧
    Close N t (a+b) (C+5) ∧ Close d (r%d) (α+β) C := by
  let k := (α+β+ε)/D
  have kb : -(C+3) ≤ k ∧ k ≤ C+3 := floor_bound v.lb v.rb lo hi
  obtain ⟨l,h⟩ := u.rem
  have pD : 0 < D := by omega
  have rst : Ordinary D ((α+β+ε)%D) :=
    ⟨Int.emod_nonneg _ (Int.ne_of_gt pD),Int.emod_lt_of_pos _ pD⟩
  have q : k*D + (α+β+ε)%D = α+β+ε := by
    rw [Int.mul_comm,Int.mul_ediv_add_emod]
  have rel : t*D+r = (a+b+η₀-η+k+j*N)*D + (α+β+ε)%D := by
    have rhs := v.sum
    have lhs := u.eq
    rw [Int.add_mul,Int.add_mul,Int.sub_mul,Int.add_mul]
    omega
  obtain ⟨ht,hr⟩ := u.rem.unique rst rel
  refine ⟨kb.1,kb.2,?_,?_,?_,?_⟩
  · obtain ⟨lt,ut⟩ := u.angle
    change t = (a+b+η₀-η+k)%N
    rw [←Int.add_mul_emod_self_right (a+b+η₀-η+k) j N,←ht,Int.emod_eq_of_lt lt ut]
  · change r-α = β+ε-D*k
    rw [Int.mul_comm D k]
    omega
  · refine ⟨-j,?_⟩
    rw [Int.neg_mul]
    rcases u.bit with bit | bit <;> rcases v.bit with flag | flag <;> omega
  · have low : Close D r (α+β) C := ⟨k,by omega,by omega⟩
    exact (low.reduce sub).repL

theorem left_unique {a' α' : Int} (u : Ordinary D α) (v : Ordinary D α')
    (left : c=p+a*D+α) (left' : c=p+a'*D+α') : a=a' ∧ α=α' :=
  u.unique v (by omega)

theorem Bit.mul_range (u : Bit η) (p : 0 < D) : 0 ≤ η*D ∧ η*D ≤ D := by
  rcases u with u | u
  · rw [u,Int.zero_mul]; omega
  · rw [u,Int.one_mul]; omega

/-- Right uniqueness bounds, allowing a bounded change of position and
any whole-tile displacement. M is any upper bound on (R+C)/D. -/
theorem right_near (v : Bit η) (v' : Bit η')
    (rb : Signed D β) (rb' : Signed D β')
    (right : b*D+β=z-1-c+η*D) (other : b'*D+β'=z'-1-c'+η'*D)
    (tiles : z-z' = (j*N)*D + ε) (lo : -C ≤ ε) (hi : ε ≤ C)
    (cl : -R ≤ c-c') (ch : c-c' ≤ R)
    (range : R+C ≤ M*D) (sub : d ∣ D) :
    Close N b b' (3+M) ∧ Close d β β' (R+C) := by
  obtain ⟨l,h⟩ := rb
  obtain ⟨l',h'⟩ := rb'
  have pD : 0 < D := by omega
  have em := v.mul_range pD
  have em' := v'.mul_range pD
  constructor
  · refine ⟨-j,?_⟩
    rw [Int.neg_mul]
    apply scale_bound pD
    · simp only [Int.neg_mul,Int.add_mul,Int.sub_mul]
      omega
    · simp only [Int.neg_mul,Int.add_mul,Int.sub_mul]
      omega
  · apply Close.reduce _ sub
    refine ⟨b-b'-j*N-η+η',?_⟩
    simp only [Int.add_mul,Int.sub_mul]
    omega


/-- Fix the high part y of the left displacement first. For every ordinary
total choose the signed right high part, independently of the fine split. -/
theorem active_split {y : Int} (pd : 0 < d) (hy : Ordinary D y)
    (target : Ordinary (D*d) r) :
    ∃ y' s, -y ≤ y' ∧ y' < D-y ∧ Ordinary d s ∧
      ∀ x x', Ordinary d x → Signed d x' → x+x'=s →
        Ordinary (D*d) (y*d+x) ∧ Signed (D*d) (y'*d+x') ∧
        (y*d+x)+(y'*d+x')=r ∧ (y*d+x)%d=x%d ∧ (y'*d+x')%d=x'%d := by
  obtain ⟨⟨lh,hh⟩,hs,eq⟩ := target.split pd
  obtain ⟨ly,uy⟩ := And.intro hy.1 hy.2
  refine ⟨r/d-y,r%d,by omega,by omega,hs,?_⟩
  intro x x' hx hx' split
  have yd : Signed D (r/d-y) := ⟨by omega,by omega⟩
  refine ⟨hy.join hx,yd.join hx',?_,?_,?_⟩
  · rw [Int.sub_mul]
    omega
  · rw [Int.add_comm,Int.add_mul_emod_self_right]
  · rw [Int.add_comm,Int.add_mul_emod_self_right]

/-- Physical remainders cancel in the absolute cap formula on each
simultaneous part given by §2.8. T is the shift-independent constant. -/
theorem absolute_cap {T ℓ w B k : Int}
    (sector : w-a=T-ℓ) (pos : c=p+ℓ*D+α) (rem : β=r-α) :
    c+(B+w-a)*D+(β+ε-D*k)=p+(B+T)*D+r+ε-D*k := by
  rw [pos,rem,show B+w-a=B+(T-ℓ) by omega,Int.add_mul,Int.sub_mul,Int.add_mul]
  omega

/-- In units of raw letters this is the estimate behind (14.4).
There is no rounding convention hidden in the statement. -/
theorem direction {p' t' r' : Int} (u : Actual D N p z η₀ t r)
    (v : Actual D N p' z' η' t' r')
    (tiles : z-z' = (j*N)*D + ε) (lo : -C ≤ ε) (hi : ε ≤ C) :
    Close (N*D) ((t-t')*D) (p'-p) (C+2*D) := by
  have e := u.eq
  have e' := v.eq
  obtain ⟨lr,hr⟩ := u.rem
  obtain ⟨lr',hr'⟩ := v.rem
  have pp : 0 < D := by omega
  have bu := u.bit.mul_range pp
  have bv := v.bit.mul_range pp
  refine ⟨-j,?_⟩
  rw [Int.neg_mul,←Int.mul_assoc,Int.sub_mul]
  omega

/-- Equal scalar numbers are impossible if the positions are farther
apart than the allowed error and less than one period minus that error.
In particular a distinguishing digit exists in §14.3. -/
theorem separated {p' t' r' : Int} (u : Actual D N p z η₀ t r)
    (v : Actual D N p' z' η' t' r')
    (tiles : z-z' = (j*N)*D + ε) (lo : -C ≤ ε) (hi : ε ≤ C)
    (apart : C+2*D < p'-p ∨ C+2*D < p-p')
    (short : p'-p < N*D-(C+2*D) ∧ p-p' < N*D-(C+2*D)) :
    t ≠ t' := by
  intro eq
  obtain ⟨k,l,h⟩ := direction u v tiles lo hi
  rw [eq,Int.sub_self,Int.zero_mul] at l h
  have dp := u.rem
  have pn := u.angle
  obtain ⟨_,_⟩ := dp
  obtain ⟨_,_⟩ := pn
  have nd : 0 ≤ N*D := Int.mul_nonneg (by omega) (by omega)
  by_cases z0 : k = 0
  · rw [z0,Int.zero_mul] at l h
    omega
  by_cases kp : k > 0
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) nd
    rw [Int.one_mul] at this
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) nd
    rw [Int.neg_mul,Int.one_mul] at this
    omega

end GSH.Mix.Angular

