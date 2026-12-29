module

public import GSH.Mix.Carry

@[expose] public section

/-!
Nested remainders, common breakpoints and the simultaneous four-part
formula for §2.8. The indices here count digits. They need not be adjacent
to correspond to consecutive report modules. No chosen tag, marker, word or
part appears in the hypotheses other than the two integer width bounds.
-/

set_option autoImplicit false
namespace GSH.Mix.Sectors
open GSH.Mix.Carry

variable {C : Clock} {m i j z h : Nat} {x y : Int}

noncomputable def digits (c : Clock) (n : Nat) (a : Int) : Nat → Int :=
  Classical.choose (c.decode (m := n) (Int.emod_nonneg a (Int.ne_of_gt (c.pos n)))
     (Int.emod_lt_of_pos a (c.pos n)))

noncomputable def read (c : Clock) (n i : Nat) (a : Int) :=
  val c (digits c n a) i

theorem equation (c : Clock) (n : Nat) (a : Int) :
    Canonical c (digits c n a) n ∧ read c n n a = a % c.w n := by
  exact Classical.choose_spec (c.decode (m := n) (Int.emod_nonneg a (Int.ne_of_gt (c.pos n)))
     (Int.emod_lt_of_pos a (c.pos n)))

theorem range (c : Clock) (im : i ≤ m) (a : Int) :
    0 ≤ read c m i a ∧ read c m i a < c.w i :=
  (equation c m a).1.range _ im

theorem rem (c : Clock) (im : i < m) (a : Int) :
    read c m i a = read c m (i+1) a % c.w i :=
  ((equation c m a).1.rem im).symm

/-- A nontruncated block can be reduced modulo its first weight at once. -/
theorem plain (c : Clock) (ij : i ≤ j) (jm : j ≤ m)
    (unbroken : ∀ k, i ≤ k → k < j → c.skip k = 0) (a : Int) :
    read c m i a = read c m j a % c.w i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    obtain ⟨lo,hi⟩ := range c jm a
    rw [e,Int.emod_eq_of_lt lo hi]
  | succ j ih =>
    by_cases e : i = j+1
    · obtain ⟨lo,hi⟩ := range c jm a
      rw [e,Int.emod_eq_of_lt lo hi]
    have ij' : i ≤ j := by omega
    have mul : ∀ k, i ≤ k → k ≤ j → c.w i ∣ c.w k := by
      intro k ik kj
      induction k with
      | zero =>
        have : i = 0 := by omega
        rw [this]
        exact ⟨1, by simp⟩
      | succ k ih =>
        by_cases e : i = k+1
        · rw [e]
          exact ⟨1, by simp⟩
        obtain ⟨p,eq⟩ := ih (by omega) (by omega)
        rw [c.step,unbroken k (by omega) (by omega),Int.sub_zero,eq]
        exact ⟨c.b k * p,by grind⟩
    rw [ih ij' (by omega) (fun k ik kj => unbroken k ik (by omega)),
        rem c (show j < m by omega),Int.emod_emod_of_dvd _ (mul j ij' (Nat.le_refl _))]

/-- An equality at an upper prefix determines all lower remainders. -/
theorem project (c : Clock) (ij : i ≤ j) (jm : j ≤ m)
    (eq : read c m j x = y % c.w j) :
    read c m i x = read c j i y := by
  have same := ((equation c m x).1.down jm).unique (equation c j y).1
    (eq.trans (equation c j y).2.symm)
  apply val_eq
  exact fun k ki => same k (Nat.lt_of_lt_of_le ki ij)

/-- One scalar increment in one ordinary modulus. -/
theorem one (a b : Int) (p : 0 < b) :
    (a+1) % b = a % b + 1 ∨ (a % b = b-1 ∧ (a+1)%b = 0) := by
  have lo := Int.emod_nonneg a (Int.ne_of_gt p)
  have hi := Int.emod_lt_of_pos a p
  rw [←Int.emod_add_emod]
  by_cases e : a % b = b-1
  · right
    refine ⟨e,?_⟩
    rw [show a % b + 1 = b by omega,Int.emod_self]
  · exact Or.inl (Int.emod_eq_of_lt (by omega) (by omega))


/-- The linear part of a transition is simultaneous over all higher digits. -/
def Linear (C : Clock) (m i : Nat) (x y : Int) : Prop :=
  ∀ j, i ≤ j → j ≤ m → read C m j y = read C m j x + (y-x)

theorem Linear.compose {u v w : Int} (a : Linear C m i u v) (b : Linear C m i v w) :
    Linear C m i u w := by
  intro j ij jm
  rw [b j ij jm,a j ij jm]
  omega

theorem Linear.rev (a : Linear C m i x y) : Linear C m i y x := by
  intro j ij jm
  rw [a j ij jm]
  omega

/-- A reset at any higher weight is also one here. The run ending at this
increment can lose at most one unit for each intervening omission. -/
theorem step (c : Clock) (im : i ≤ m) (hi : 0 < i)
    (gap : c.lost m + 1 < c.b 0) (a : Int) :
    Linear c m i a (a+1) ∨
    (read c m i (a+1) = 0 ∧
      c.w i - 1 - (c.lost m - c.lost i) ≤ read c m i a) := by
  have eq : i + (m-i) = m := by omega
  generalize m-i = t at eq
  induction t generalizing i with
  | zero =>
    have e : i=m := by omega
    subst i
    rcases one a (c.w m) (c.pos m) with up | reset
    · left
      intro j mj jm
      have : j=m := by omega
      rw [this,(equation c m (a+1)).2,(equation c m a).2,up]
      omega
    · right
      rw [(equation c m (a+1)).2,(equation c m a).2,reset.1,reset.2]
      omega
  | succ t ih =>
    have lt : i < m := by omega
    have mn := c.more im
    have mp := c.lostNonneg i
    have lb := c.lower hi
    rcases ih (i := i+1) lt (by omega) (by omega) with up | reset
    · have shifted := up _ (Nat.le_refl (i+1)) lt
      rw [show a+1-a = 1 by omega] at shifted
      have arrival : read c m i (a+1) = (read c m (i+1) a + 1) % c.w i := by
        rw [rem c lt,shifted]
      rcases one (read c m (i+1) a) (c.w i) (c.pos i) with next | zero
      · left
        intro j ij jm
        by_cases e : i=j
        · subst j
          rw [arrival,next,rem c lt a]
          omega
        · exact up _ (by omega) jm
      · right
        rw [arrival,zero.2,rem c lt a,zero.1]
        omega
    · right
      obtain ⟨r0,r1⟩ := reset
      obtain ⟨_,upper⟩ := range c (i:=i+1) lt a
      have base := c.step i
      have lost := c.add i
      have bit := c.bit i
      let u := read c m (i+1) a - (c.b i - 1) * c.w i
      have small : 0 ≤ u ∧ u < c.w i ∧
          c.w i - 1 - (c.lost m - c.lost i) ≤ u := by
        dsimp only [u]
        rw [Int.sub_mul,Int.one_mul]
        omega
      rw [rem c lt (a+1),r0,Int.zero_emod,rem c lt a,
          ←Int.sub_mul_emod_self_right (read c m (i+1) a) (c.b i-1) (c.w i),
          Int.emod_eq_of_lt small.1 small.2.1]
      exact ⟨rfl,small.2.2⟩


/-- If a segment has any reset, respectively its start and end are
close to the top and bottom of the observed weight. -/
theorem travel (c : Clock) (im : i ≤ m) (hi : 0 < i)
    (gap : c.lost m + 1 < c.b 0) (xy : x ≤ y) :
    Linear c m i x y ∨
    (c.w i - (c.lost m - c.lost i) - (y-x) ≤ read c m i x ∧
      read c m i y < y-x) := by
  have eq : y = x + ↑(y-x).toNat := by omega
  generalize (y-x).toNat = d at eq
  induction d generalizing y with
  | zero =>
    left
    have : y=x := by omega
    intro j _ _
    rw [this]
    omega
  | succ d ih =>
    let z := y-1
    have xz : x ≤ z := by dsimp [z]; omega
    have zt : z=x+↑d := by dsimp [z]; omega
    have zy : z+1=y := by dsimp [z]; omega
    have last := step c im hi gap z
    rw [zy] at last
    rcases ih xz zt with prev | prev
    · rcases last with up | endReset
      · exact Or.inl (prev.compose up)
      · right
        have atEnd := prev _ (Nat.le_refl i) im
        omega
    · right
      rcases last with up | endReset
      · have atEnd := up _ (Nat.le_refl i) im
        omega
      · omega

/-- The two pieces of a short family interval use the same indicators
at every higher coordinate. -/
theorem piece_forward (c : Clock) (im : i ≤ m) (hi : 0 < i)
    (gap : c.lost m + 1 < c.b 0)
    (xy : x ≤ y) (s : Int) (sx : s ≤ x)
    (short : y-s < c.w i - c.lost m)
    (both : (read c m i x < x-s) ↔ (read c m i y < y-s)) :
    Linear c m i x y := by
  rcases travel c im hi gap xy with ok | bad
  · exact ok
  · have := c.lostNonneg i
    have fail := both.mpr (by omega)
    omega

theorem two (c : Clock) (im : i ≤ m) (hi : 0 < i)
    (gap : c.lost m + 1 < c.b 0)
    (s : Int) (left : s ≤ x ∧ x-s < c.w i - c.lost m)
    (right : s ≤ y ∧ y-s < c.w i - c.lost m)
    (both : (read c m i x < x-s) ↔ (read c m i y < y-s)) :
    Linear c m i x y := by
  by_cases xy : x ≤ y
  · exact piece_forward c im hi gap xy s left.1 right.2 both
  · exact (piece_forward c im hi gap (by omega) s right.1 left.2 both.symm).rev


theorem transfer (c : Clock) (iz : i ≤ z) (zj : z ≤ j) (jm : j ≤ m)
    (unbroken : ∀ k, z ≤ k → k < j → c.skip k = 0)
    (T a b : Int) (bridge : ∃ k, b = a + k * c.w z) :
    read c m i (T+a) = read c z i ((read c m j (T+a) - a) + b) := by
  apply project c iz (Nat.le_trans zj jm)
  obtain ⟨k,eq⟩ := bridge
  rw [plain c zj jm unbroken,
      show read c m j (T+a) - a + b = read c m j (T+a) + k * c.w z by omega,
      Int.add_mul_emod_self_right]

/-- The two widths are for the upper and residual arguments a−ℓ and
a−ℓ₀ respectively. The middle index z is the truncated prefix T_j.
Unbrokenness is required only within that one block.
The resulting equalities hold simultaneously, with just four labels. -/
theorem four (c : Clock) (ih : 0 < h) (hz : h ≤ z) (zj : z ≤ j) (jm : j ≤ m)
    (gap : c.lost m + 1 < c.b 0)
    (unbroken : ∀ k, z ≤ k → k < j → c.skip k = 0)
    {α : Type} (T : Int) (a b : α → Int) (A B : Int)
    (bridge : ∀ u, ∃ k, b u = a u + k * c.w z)
    (upper : ∀ u, A ≤ a u ∧ a u - A < c.w j - c.lost m)
    (lower : ∀ u, B ≤ b u ∧ b u - B < c.w h - c.lost z) :
    ∃ color : α → Bool × Bool,
      ∀ u v, color u = color v →
      (∀ i, j ≤ i → i ≤ m →
          read c m i (T+a u) - a u = read c m i (T+a v) - a v) ∧
      (∀ i, h ≤ i → i ≤ z →
          read c m i (T+a u) - b u = read c m i (T+a v) - b v) := by
  refine ⟨fun u => (decide (read c m j (T+a u) < a u - A),
                   decide (read c m h (T+a u) < b u - B)),?_⟩
  intro u v same
  simp only [Prod.mk.injEq,decide_eq_decide] at same
  have u0 := upper u
  have v0 := upper v
  have u1 := lower u
  have v1 := lower v
  have first : Linear c m j (T+a u) (T+a v) := by
    apply two c jm (by omega) gap (T+A) (by omega) (by omega)
    simp only [show T + a u - (T+A) = a u - A by omega,
       show T + a v - (T+A) = a v - A by omega,same.1]
  have same_value : read c m j (T+a u) - a u = read c m j (T+a v) - a v := by
    rw [first _ (Nat.le_refl _) jm]
    omega
  let t := read c m j (T+a u) - a u
  have left : ∀ i, i ≤ z → read c m i (T+a u) = read c z i (t+b u) :=
    fun _ iz => transfer c iz zj jm unbroken T _ _ (bridge u)
  have right : ∀ i, i ≤ z → read c m i (T+a v) = read c z i (t+b v) := by
    intro i iz
    dsimp [t]
    rw [same_value]
    exact transfer c iz zj jm unbroken T _ _ (bridge v)
  have sm := c.more (Nat.le_trans zj jm)
  have second : Linear c z h (t+b u) (t+b v) := by
    apply two c hz ih (by omega) (t+B) (by omega) (by omega)
    rw [←left h hz,←right h hz,show t + b u - (t+B) = b u - B by omega,
       show t + b v - (t+B) = b v - B by omega]
    exact same.2
  constructor
  · intro i ji im
    rw [first _ ji im]
    omega
  · intro i hi iz
    rw [left _ iz,right _ iz,second _ hi iz]
    omega

end GSH.Mix.Sectors


