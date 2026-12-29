module

public import Std

@[expose] public section

/-!
A truncated mixed radix system. Each step either uses the full set of
extensions of a legal prefix, or omits its unique largest extension.
The main arithmetic estimate treats up to six independent signed words,
with a bounded initial error. No coprimality hypotheses occur here.
-/

set_option autoImplicit false
namespace GSH.Mix.Carry

structure Clock where
  b : Nat → Int
  w : Nat → Int
  skip : Nat → Int
  lost : Nat → Int
  bnd : ∀ i, 2 ≤ b i
  start : w 0 = 1
  step : ∀ i, w (i+1) = b i * w i - skip i
  init : skip 0 = 0
  bit : ∀ i, skip i = 0 ∨ skip i = 1
  zero : lost 0 = 0
  add : ∀ i, lost (i+1) = lost i + skip i

variable {C : Clock} {i j m : Nat} {d : Nat → Int}

theorem Clock.first (c : Clock) : c.w 1 = c.b 0 := by
  rw [c.step 0,c.start,c.init,Int.mul_one,Int.sub_zero]

theorem Clock.full (c : Clock) (j : Nat) : c.lost j ≤ c.lost (j+1) := by
  have := c.bit j
  rw [c.add j]
  omega

theorem Clock.more (c : Clock) (ij : i ≤ j) : c.lost i ≤ c.lost j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    exact e ▸ Int.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · exact e ▸ Int.le_refl _
    exact Int.le_trans (ih (by omega)) (c.full j)

theorem Clock.lostNonneg (c : Clock) (j : Nat) : 0 ≤ c.lost j := by
  have := c.more (Nat.zero_le j)
  rwa [c.zero] at this

theorem Clock.pos (c : Clock) (j : Nat) : 0 < c.w j := by
  induction j with
  | zero => rw [c.start]; decide
  | succ j ih =>
    have bit := c.bit j
    have eq := c.step j
    have := Int.mul_le_mul_of_nonneg_right (c.bnd j) (Int.le_of_lt ih)
    omega

theorem Clock.grows (c : Clock) (j : Nat) : c.w j ≤ c.w (j+1) := by
  have bit := c.bit j
  have eq := c.step j
  have pos := c.pos j
  have := Int.mul_le_mul_of_nonneg_right (c.bnd j) (Int.le_of_lt pos)
  omega

theorem Clock.lower (c : Clock) (h : 0 < j) : c.b 0 ≤ c.w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · rw [e,c.first]; exact Int.le_refl _
    exact Int.le_trans (ih (by omega)) (c.grows j)

def val (c : Clock) (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => val c d n + d n * c.w n

def Ordinary (c : Clock) (d : Nat → Int) (m : Nat) : Prop :=
  ∀ j, j < m → 0 ≤ d j ∧ d j < c.b j

structure Canonical (c : Clock) (d : Nat → Int) (m : Nat) : Prop where
  digits : Ordinary c d m
  range : ∀ j, j ≤ m → 0 ≤ val c d j ∧ val c d j < c.w j

theorem Canonical.down (a : Canonical C d m) (ij : i ≤ m) : Canonical C d i :=
  ⟨fun _ hj => a.digits _ (Nat.lt_of_lt_of_le hj ij),
   fun _ hj => a.range _ (Nat.le_trans hj ij)⟩

theorem val_eq {f : Nat → Int} (eq : ∀ i, i < m → d i = f i) :
    val C d m = val C f m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [val,val,eq _ (by omega),ih (fun i h => eq i (by omega))]

theorem Canonical.extend (a : Canonical C d j) (hd : 0 ≤ d j) (hb : d j < C.b j) :
    Canonical C d (j+1) ↔ ¬(C.skip j = 1 ∧ val C d j = C.w j - 1 ∧ d j = C.b j - 1) := by
  obtain ⟨lo,hi⟩ := a.range j (Nat.le_refl j)
  have p := C.pos j
  have step := C.step j
  constructor
  · intro h bad
    have upper := (h.range (j+1) (Nat.le_refl _)).2
    rw [val,bad.2.1,bad.2.2,Int.sub_mul,Int.one_mul] at upper
    omega
  · intro ok
    constructor
    · intro i e
      by_cases h : i = j
      · exact h.symm ▸ And.intro hd hb
      exact a.digits _ (by omega)
    intro i e
    by_cases last : i = j+1
    · rw [last,val]
      have bit := C.bit j
      constructor
      · have := Int.mul_nonneg hd (Int.le_of_lt p)
        omega
      by_cases eq : d j = C.b j - 1
      · rw [eq,Int.sub_mul,Int.one_mul]
        omega
      have h : d j ≤ C.b j - 2 := by omega
      have bound := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
      rw [Int.sub_mul] at bound
      omega
    exact a.range _ (by omega)


theorem Clock.decode (c : Clock) {t : Int} (lo : 0 ≤ t) (hi : t < c.w m) :
    ∃ f, Canonical c f m ∧ val c f m = t := by
  induction m generalizing t with
  | zero =>
    rw [c.start] at hi
    refine ⟨fun _ => 0,⟨fun i h => by omega,?_⟩,?_⟩
    · intro i h
      have : i=0 := by omega
      rw [this,c.start,val]
      decide
    · rw [val]; omega
  | succ j ih =>
    have p := c.pos j
    have bit := c.bit j
    have step := c.step j
    have qp := Int.ediv_nonneg lo (Int.le_of_lt p)
    have qb : t / c.w j < c.b j := Int.ediv_lt_of_lt_mul p (by omega)
    obtain ⟨f,canon,correct⟩ := ih (Int.emod_nonneg _ (Int.ne_of_gt p))
      (Int.emod_lt_of_pos t p)
    let g (i : Nat) := if i = j then t / c.w j else f i
    have gj : g j = t / c.w j := by simp [g]
    have base : ∀ i, i < j → g i = f i := by
      intro i h
      simp [g,Nat.ne_of_lt h]
    have total : val c g (j+1) = t := by
      rw [val,gj,val_eq base,correct,Int.mul_comm,Int.add_comm,Int.mul_ediv_add_emod]
    refine ⟨g,⟨?_,?_⟩,total⟩
    · intro i h
      by_cases e : i = j
      · rw [e,gj]; exact ⟨qp,qb⟩
      rw [base _ (by omega)]
      exact canon.digits _ (by omega)
    · intro i h
      by_cases e : i = j+1
      · rw [e,total]; exact ⟨lo,hi⟩
      rw [val_eq (d := g) (f := f) (fun t ht => base t (by omega))]
      exact canon.range _ (by omega)

/-- Every lower prefix can be recovered by the next Euclidean reduction. -/
theorem Canonical.rem (a : Canonical C d m) (ij : i < m) :
    val C d (i+1) % C.w i = val C d i := by
  obtain ⟨lo,hi⟩ := a.range i (Nat.le_of_lt ij)
  rw [val, Int.add_mul_emod_self_right, Int.emod_eq_of_lt lo hi]

theorem Canonical.unique {f : Nat → Int} (a : Canonical C d m) (b : Canonical C f m)
    (eq : val C d m = val C f m) : ∀ i, i < m → d i = f i := by
  induction m with
  | zero => intro i hi; omega
  | succ j ih =>
    have prev : val C d j = val C f j := by
      rw [←a.rem (Nat.lt_succ_self j),eq,b.rem (Nat.lt_succ_self j)]
    intro i hi
    by_cases e : i = j
    · rw [e]
      have p := C.pos j
      rw [val,val,prev] at eq
      exact Int.le_antisymm (Int.le_of_mul_le_mul_right (by omega) p)
             (Int.le_of_mul_le_mul_right (by omega) p)
    exact ih (a.down (Nat.le_succ j)) (b.down (Nat.le_succ j)) prev _ (by omega)

theorem Ordinary.lower (a : Ordinary C d m) (h : i ≤ m) : Ordinary C d i :=
  fun j hj => a j (Nat.lt_of_lt_of_le hj h)

/-- A telescoping estimate for an arbitrary nonnegative expansion. -/
theorem Ordinary.upper (a : Ordinary C d m) :
    val C d m ≤ C.w m - 1 + C.lost m := by
  induction m with
  | zero => rw [val,C.start,C.zero]; decide
  | succ j ih =>
    have h := ih (a.lower (Nat.le_succ _))
    obtain ⟨_,hi⟩ := a j (Nat.lt_succ_self j)
    have b := Int.mul_le_mul_of_nonneg_right (show d j ≤ C.b j - 1 by omega)
         (Int.le_of_lt (C.pos j))
    rw [Int.sub_mul,Int.one_mul] at b
    rw [val,C.step,C.add]
    omega

/-- A near-maximal tuple with defect below the bottom radix is fixed off
the bottom digit. This is why one fixed-left witness separates all omitted
tuples which involve any given reporting block. -/
theorem Ordinary.high (a : Ordinary C d m) (h : 0 < m)
    (z : C.w m - 1 + C.lost m - val C d m < C.b 0) :
    d 0 = (C.b 0 - 1) - (C.w m - 1 + C.lost m - val C d m) ∧
    (∀ i, 0 < i → i < m → d i = C.b i - 1) := by
  induction m with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · rw [e,C.first,C.add,C.zero,C.init,val,val,C.start,Int.mul_one]
      constructor
      · omega
      · intro i i0 hi; omega
    have ap := a.lower (Nat.le_succ j)
    have prev := ap.upper
    have p := C.pos j
    have fi := C.lower (j := j) (by omega)
    have hb := (a _ (Nat.lt_succ_self j)).2
    have top : d j = C.b j - 1 := by
      by_cases eq : d j = C.b j - 1
      · exact eq
      have h' := Int.mul_le_mul_of_nonneg_right (show d j ≤ C.b j - 2 by omega)
        (Int.le_of_lt p)
      rw [Int.sub_mul] at h'
      rw [val,C.step,C.add] at z
      omega
    have diff : C.w (j+1) - 1 + C.lost (j+1) - val C d (j+1) =
        C.w j - 1 + C.lost j - val C d j := by
      rw [val,top,Int.sub_mul,Int.one_mul,C.step,C.add]
      omega
    rw [diff] at z ⊢
    obtain ⟨r,all⟩ := ih ap (by omega) z
    refine ⟨r,?_⟩
    intro i i0 hi
    by_cases eq : i = j
    · exact eq.symm ▸ top
    · exact all _ i0 (by omega)


def Signed (c : Clock) (d : Nat → Int) (m : Nat) : Prop :=
  ∀ i, i < m → -c.b i < d i ∧ d i < c.b i

theorem Signed.neg (a : Signed C d m) : Signed C (fun j => -d j) m := by
  intro i hi
  have := a i hi
  change -C.b i < -d i ∧ -d i < C.b i
  omega

def merge : List (Nat → Int) → Nat → Int
  | [], _ => 0
  | f :: t, i => f i + merge t i

theorem value_merge (c : Clock) (p : List (Nat → Int)) (n : Nat) :
    val c (merge p) n = (p.map fun f => val c f n).sum := by
  induction p with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction n with
    | zero => rfl
    | succ n ih => rw [val,ih,merge,Int.zero_mul,Int.zero_add]
  | cons f p ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    clear ih
    induction n with
    | zero => simp [val]
    | succ j ih =>
      rw [val,val,val,ih,merge,Int.add_mul]
      omega

def Bounded (c : Clock) (d : Nat → Int) (m : Nat) : Prop :=
  ∀ j, j < m → -6 * (c.b j - 1) ≤ d j ∧ d j ≤ 6 * (c.b j - 1)

theorem merged_bound {p : List (Nat → Int)}
    (ok : ∀ f, f ∈ p → Signed C f m) (hm : p.length ≤ 6) :
    Bounded C (merge p) m := by
  intro i hi
  have aux : -(p.length : Int) * (C.b i - 1) ≤ merge p i ∧
             merge p i ≤ (p.length : Int) * (C.b i - 1) := by
    clear hm
    induction p with
    | nil => simp [merge]
    | cons f p ih =>
      have ft := ok f (by simp) i hi
      have it := ih (fun g h => ok g (by simp [h]))
      rw [merge,List.length_cons,Int.natCast_add,Int.natCast_one,Int.neg_mul,Int.add_mul,
          Int.one_mul]
      rw [Int.neg_mul] at it
      omega
  have c6 : (p.length : Int) ≤ 6 := by omega
  have hi6 := Int.mul_le_mul_of_nonneg_right c6 (show 0 ≤ C.b i - 1 by
      have := C.bnd i; omega)
  rw [Int.neg_mul] at aux
  omega

theorem Bounded.lower (a : Bounded C d m) (h : i ≤ m) : Bounded C d i :=
  fun j hj => a j (Nat.lt_of_lt_of_le hj h)

theorem Bounded.prefix (a : Bounded C d m) :
    -6 * (C.w m - 1 + C.lost m) ≤ val C d m ∧
    val C d m ≤ 6 * (C.w m - 1 + C.lost m) := by
  induction m with
  | zero => rw [val,C.start,C.zero]; decide
  | succ j ih =>
    have h := ih (a.lower (Nat.le_succ _))
    obtain ⟨lo,hi⟩ := a j (Nat.lt_succ_self j)
    have p := Int.le_of_lt (C.pos j)
    have l := Int.mul_le_mul_of_nonneg_right lo p
    have u := Int.mul_le_mul_of_nonneg_right hi p
    rw [Int.mul_assoc,Int.sub_mul,Int.one_mul] at l u
    rw [val,C.step,C.add]
    omega


variable {x y : Nat → Int} {r e k : Int}

/-- A sufficiently large bottom digit absorbs the cumulative defect. -/
structure Context (C : Clock) (x y : Nat → Int) (m : Nat) (r : Int) : Prop where
  src : Bounded C x m
  tgt : Canonical C y m
  err : 0 ≤ r
  room : r + 7 * C.lost m < C.b 0

/-- Relation at the split just below digit i. -/
structure Cut (C : Clock) (x y : Nat → Int) (m : Nat) (r : Int)
    (i : Nat) (e k : Int) : Prop where
  le : i ≤ m
  lo : -(r + 7 * (C.lost m - C.lost i)) ≤ e
  hi : e ≤ r + 7 * (C.lost m - C.lost i)
  eq : val C x i + e = val C y i + k * C.w i

theorem Cut.small (z : Cut C x y m r i e k) (a : Context C x y m r)
    (pos : 0 < i) : -7 ≤ k ∧ k ≤ 7 := by
  obtain ⟨lb,ub⟩ := (a.src.lower z.le).prefix
  obtain ⟨ly,uy⟩ := a.tgt.range i z.le
  have eq := z.eq
  have lo := z.lo
  have hi := z.hi
  have bound := C.lower pos
  have room := a.room
  have nonneg := C.lostNonneg i
  have p := C.pos i
  have step1 : -8 * C.w i < k * C.w i := by omega
  have step2 : k * C.w i < 8 * C.w i := by omega
  have lo' : -8 < k := by
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt p)
    omega
  have hi' : k < 8 := by
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt p)
    omega
  omega

theorem Cut.bound (z : Cut C x y m r i e k) (a : Context C x y m r) :
    -(r + 7 * C.lost m + 7) ≤ k ∧ k ≤ r + 7 * C.lost m + 7 := by
  by_cases zero : i=0
  · subst i
    have eq := z.eq
    have lo := z.lo
    have hi := z.hi
    rw [val,val,C.start,Int.mul_one] at eq
    rw [C.zero] at lo hi
    omega
  have small := z.small a (by omega)
  have e0 := a.err
  have n0 := C.lostNonneg m
  omega

theorem Cut.down (z : Cut C x y m r (i+1) e k) (a : Context C x y m r) :
    Cut C x y m r i (e + k * C.skip i) (y i - x i + k * C.b i) := by
  have le := z.le
  have eq := z.eq
  rw [val,val,C.step,Int.mul_sub,←Int.mul_assoc] at eq
  have lo := z.lo
  have hi := z.hi
  rw [C.add] at lo hi
  have small := z.small a (Nat.succ_pos _)
  have tiny : -7 * C.skip i ≤ k * C.skip i ∧ k * C.skip i ≤ 7 * C.skip i := by
    rcases C.bit i with b | b
    · simp [b]
    · simpa [b] using small
  refine ⟨by omega, by omega, by omega,?_⟩
  rw [Int.add_mul,Int.sub_mul]
  omega

theorem Cut.below (z : Cut C x y m r j e k) (a : Context C x y m r) (ij : i ≤ j) :
    ∃ e' k', Cut C x y m r i e' k' := by
  induction j generalizing e k with
  | zero =>
    have : i=0 := by omega
    exact ⟨e,k,this.symm ▸ z⟩
  | succ j ih =>
    by_cases eq : i=j+1
    · exact ⟨e,k,eq.symm ▸ z⟩
    exact ih (z.down a) (by omega)

/-- The bounded error formulation of cyclic distance. -/
def Close (b u v radius : Int) : Prop :=
  ∃ k, -radius ≤ u - v + k*b ∧ u - v + k*b ≤ radius

theorem Cut.all_digits (z : Cut C x y m r m e k) (a : Context C x y m r) (im : i < m) :
    Close (C.b i) (y i) (x i) (r + 7 * C.lost m + 7) := by
  obtain ⟨_,w,b⟩ := z.below a im
  exact ⟨w,(b.down a).bound a⟩


/-- Up to six signed expansions, including any negated ones, may be added
simultaneously. The chosen canonical total works at every digit, and for
every canonical encoding of that same scalar. -/
theorem six_terms (c : Clock) (m : Nat) (p : List (Nat → Int))
    (lim : p.length ≤ 6) (ok : ∀ f, f ∈ p → Signed c f m)
    (lo : -r ≤ e) (hi : e ≤ r) (room : r + 7 * c.lost m < c.b 0) :
    let t := ((p.map fun f => val c f m).sum + e) % c.w m
    (∃ y, Canonical c y m ∧ val c y m = t) ∧
    (∀ y, Canonical c y m → val c y m = t →
      ∀ i, i < m → Close (c.b i) (y i) (merge p i) (r + 7 * c.lost m + 7)) := by
  let a := (p.map fun f => val c f m).sum + e
  have positive := c.pos m
  refine ⟨c.decode (Int.emod_nonneg a (Int.ne_of_gt positive))
                   (Int.emod_lt_of_pos a positive),?_⟩
  intro y cy eq i im
  have ctx : Context c (merge p) y m r :=
    ⟨merged_bound ok lim,cy,by omega,room⟩
  have cut : Cut c (merge p) y m r m e (a / c.w m) := by
    refine ⟨Nat.le_refl _,by omega,by omega,?_⟩
    rw [value_merge,eq,Int.mul_comm,Int.add_comm (a % c.w m),Int.mul_ediv_add_emod]
  exact cut.all_digits ctx im

end GSH.Mix.Carry

