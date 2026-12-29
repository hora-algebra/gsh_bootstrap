import GSH.Probability

/-!
# A polynomial bound for the cyclic separation lemma

An alternative proof of (2.1), independent of the level induction.
Each block uses six digits in base 19. A family of four-color maps
supplies all comparisons. A guard place handles arbitrary tolerance.

The public results are GSH.Polynomial.bit_bound and
GSH.Polynomial.polynomial_separation. The target is exactly
GSH.Cyclic.Separated, the structure used by the main proof.
-/

set_option autoImplicit false

/-! ## Universal families -/

namespace GSH.Polynomial
open GSH.Count

variable {A B X : Type}

/-- A sample meeting each of fewer than 2^r requests.
Every request succeeds on at least 1/M of the base list. -/
private theorem hitting (s : List A) (d : A) (pos : 0 < s.length)
    (req : List B) (P : B → A → Prop) (M r : Nat) (hm : 0 < M)
    (size : req.length < 2^r)
    (ok : ∀ i ∈ req, s.length ≤ M * cnt s (P i)) :
    ∃ t : List A, t.length ≤ M*r ∧ ∀ i ∈ req, ∃ a ∈ t, P i a := by
  let js := List.range (M*r)
  let rows := draws s d js
  let bad (i : B) (x : Nat → A) := ∀ j ∈ js, ¬ P i (x j)
  have nd : js.Nodup := List.nodup_range
  have len : js.length = M*r := List.length_range
  have few (i : B) (hi : i ∈ req) : 2^r * cnt rows (bad i) ≤ rows.length := by
    have drop := miss_drop (cnt_split s (P i)) (ok i hi) hm r
    have e := all_mass s d nd nd (fun _ h => h) (fun a => ¬ P i a)
    rw [len] at e
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n:=M*r))
    unfold cnt rows bad
    rw [Nat.mul_assoc, e, ← Nat.mul_assoc, Nat.mul_comm (2^r), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ drop
  have nonempty : 0 < rows.length := by
    unfold rows
    rw [draws_len]
    exact Nat.pow_pos pos
  obtain ⟨x, _, good⟩ := cnt_exists_many size nonempty few
  refine ⟨js.map x, by simp [len], ?_⟩
  intro i hi
  apply Classical.byContradiction
  intro none
  exact good i hi (fun j hj h => none ⟨x j, List.mem_map_of_mem hj, h⟩)

/-- Force the first coordinates to take prescribed values.
For each continuation of the draw, selecting f i at every initial
coordinate i produces one successful draw. -/
private theorem fix_prefix [DecidableEq X] (s : List A) (d : A)
    (f : X → A) (hf : ∀ i, f i ∈ s) (t v : List X) :
    (draws s d v).length ≤
      cnt (draws s d (t ++ v)) (fun g => ∀ i ∈ t, g i = f i) := by
  induction t with
  | nil => simp [cnt, ind, const]
  | cons i t ih =>
    rw [cnt, List.cons_append, draws_cons]
    apply Nat.le_trans ih
    apply Nat.le_trans _ (le_mass _ (hf i))
    apply cnt_le (Q := fun g => ∀ j ∈ i::t, setAt g i (f i) j = f j)
    intro g good j hj
    by_cases eq : j = i
    · simp [setAt, eq]
    · simp [setAt, eq, good j ((List.mem_cons.mp hj).resolve_left eq)]

/-- Realizing a prescribed map on k or fewer points has probability
at least the reciprocal of the alphabet size to the power k. -/
private theorem realize [DecidableEq X] (s : List A) (d : A)
    (pos : 0 < s.length) (f : X → A) (hf : ∀ i, f i ∈ s)
    {l : List X} (nd : l.Nodup) (all : ∀ i, i ∈ l)
    (u : List X) {k : Nat} (hu : u.length ≤ k) :
    (draws s d l).length ≤ s.length^k *
      cnt (draws s d l) (fun g => ∀ i ∈ u, g i = f i) := by
  obtain ⟨t, nt, le, mem⟩ := thin u
  obtain ⟨v, p⟩ := Count.extend nd nt (fun i _ => all i)
  have hit := fix_prefix s d f hf t v
  simp only [mem] at hit
  unfold cnt at hit ⊢
  rw [draws_perm s d p nd, draws_len, p.length_eq, List.length_append, Nat.pow_add]
  rw [draws_len] at hit
  exact Nat.mul_le_mul (Nat.pow_le_pow_right pos (Nat.le_trans le hu)) hit

/-- A universal family for restrictions to at most four points.
Any prescribed values, including equal values on distinct points,
are possible. The input list can have repetitions. -/
theorem maps {X : Type} (l : List X) (all : ∀ x, x ∈ l) (n : Nat) (bound : l.length ≤ 2^n) :
    ∃ S : List (X → Fin 4), S.length ≤ 256*(4*n+9) ∧
    ∀ a b c d : X, ∀ f : X → Fin 4, ∃ g ∈ S,
      g a = f a ∧ g b = f b ∧ g c = f c ∧ g d = f d := by
  classical
  obtain ⟨t, nd, _, mem⟩ := thin l
  let colors := List.finRange 4
  let qs := pairs (pairs l l) (pairs l l)
  let points (q : (X × X) × (X × X)) := [q.1.1, q.1.2, q.2.1, q.2.2]
  -- Each assignment is itself a map, so repeated coordinates are consistent.
  let req := qs.flatMap fun q => (draws colors 0 (points q)).map (q, ·)
  let P (i : ((X × X) × (X × X)) × (X → Fin 4)) (g : X → Fin 4) :=
    ∀ x ∈ points i.1, g x = i.2 x
  -- There are at most |l|⁴ · 4⁴ ≤ 2^(4n+8) requests, counting multiplicities.
  have size : req.length < 2^(4*n+9) := by
    simp only [req, List.length_flatMap, List.length_map, draws_len, colors,
      List.length_finRange, points, List.length_cons, List.length_nil, Cyclic.sum_const,
      qs, pairs_len]
    have h := Nat.mul_le_mul bound bound
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (4^4) (Nat.mul_le_mul h h))
    rw [← Nat.pow_add, ← Nat.pow_add, show 4^4 = 2^8 from rfl, ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (draws colors 0 t).length := by
    rw [draws_len]
    exact Nat.pow_pos (by decide)
  have ok (i) (_ : i ∈ req) :
      (draws colors 0 t).length ≤ 256 * cnt (draws colors 0 t) (P i) := by
    rw [show 256 = colors.length^4 by simp [colors]]
    exact realize colors 0 (by decide) i.2 (fun _ => fin_mem _) nd
      (fun x => (mem x).mpr (all x)) (points i.1) (k:=4) (Nat.le_refl _)
  obtain ⟨S, len, good⟩ := hitting _ (fun _ => 0) pos req P 256 _ (by decide) size ok
  refine ⟨S, len, ?_⟩
  intro a b c d f
  let q := ((a, b), (c, d))
  have hq : q ∈ qs := by simp [q, qs, pairs_mem, all]
  obtain ⟨u, hu, fits⟩ := draws_mem colors 0 (points q) f (fun _ => fin_mem _)
  have here : (q, u) ∈ req :=
    List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  obtain ⟨g, hg, hit⟩ := good _ here
  have agree : ∀ x ∈ points q, g x = f x := fun x hx => (hit x hx).trans (fits x hx)
  exact ⟨g, hg, by simpa [points, q] using agree⟩

end GSH.Polynomial

/-! ## Carries -/

namespace GSH.Polynomial

variable {B n r x y z t M : Int}

/-- The digit at place value n in radix B. -/
def digit (B n x : Int) := x / n % B

theorem project_eq (h : x % M = y % M) (d : n ∣ M) : x % n = y % n := by
  rw [← Int.emod_emod_of_dvd x d, ← Int.emod_emod_of_dvd y d, h]

theorem digit_eq (p : 0 < n) (h : x % M = y % M) (d : n * B ∣ M) :
    digit B n x = digit B n y := by
  obtain ⟨k,e⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (project_eq h d))
  have eq : x = y + n * (B * k) := by rw [← Int.mul_assoc, ← e]; omega
  unfold digit
  rw [eq,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),Int.add_mul_emod_self_left]

/-- The difference of four lower parts and the external error has
absolute value less than twice the place value. If the error is large
the two left lower parts have to coincide. -/
theorem carry (p : 0 < n) (d : n * B ∣ M)
    (h : Close M r (x+y) (z+t)) (lo : r ≤ 1 ∨ (r < n ∧ x % n = z % n)) :
    Close B 1 (digit B n x + digit B n y) (digit B n z + digit B n t) := by
  obtain ⟨e,el,eu,eq⟩ := h.reduce d
  obtain ⟨k,ek⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  let a := x/n + y/n
  let b := z/n + t/n
  let c := B*k - (a-b)
  have ec : n*c = x%n + y%n + e - (z%n + t%n) := by
    dsimp only [c,a,b]
    rw [Int.mul_sub, ← Int.mul_assoc, ← ek,Int.mul_sub,Int.mul_add,Int.mul_add]
    have := Int.mul_ediv_add_emod x n
    have := Int.mul_ediv_add_emod y n
    have := Int.mul_ediv_add_emod z n
    have := Int.mul_ediv_add_emod t n
    omega
  have near : -(n*2) < n*c ∧ n*c < n*2 := by
    have low (v : Int) := Int.emod_nonneg v (Int.ne_of_gt p)
    have high (v : Int) := Int.emod_lt_of_pos v p
    have := low x
    have := low y
    have := low z
    have := low t
    have := high x
    have := high y
    have := high z
    have := high t
    omega
  have cl : -1 ≤ c := by
    apply Classical.byContradiction
    intro cf
    have hh := Int.mul_le_mul_of_nonneg_left (show c ≤ -2 by omega) (Int.le_of_lt p)
    omega
  have cu : c ≤ 1 := by
    apply Classical.byContradiction
    intro cf
    have hh := Int.mul_le_mul_of_nonneg_left (show 2 ≤ c by omega) (Int.le_of_lt p)
    omega
  have raw : Close B 1 a b := by
    refine ⟨c,cl,cu,?_⟩
    rw [show a+c = b+B*k by dsimp only [c]; omega,Int.add_mul_emod_self_left]
  exact raw.of_mod (Int.add_emod ..) (Int.add_emod ..)

end GSH.Polynomial

/-! ## Combining independent digit tests -/

namespace GSH.Polynomial

variable {X Y : Type}

/-- One constraint on the two digits at each place, in increasing order. -/
def Row (P : Y → Int → Int → Prop) (B : Int) :
    (n : Int) → List (X → Y) → X → Int → Int → Prop
  | _,[],_,_,_ => True
  | n,g :: gs,a,u,v => P (g a) (digit B n u) (digit B n v) ∧
      Row P B (n*B) gs a u v

def Total (P : Y → Int → Int → Prop) (B : Int) : Prop :=
  ∀ c r, ∃ s, P c (s % B) ((r-s)%B)

namespace Row
variable {P : Y → Int → Int → Prop} {B n x y z t : Int}
    {l : List (X → Y)} {a : X}

theorem nextSize (n B : Int) (g : X → Y) (l : List (X → Y)) :
    n * B^(g::l).length = n * B * B^l.length := by
  rw [List.length_cons,Int.pow_succ',Int.mul_assoc]

theorem reach (big : 0 < B) (p : 0 < n) {g : X → Y} (mem : g ∈ l) :
    ∃ k : Int, 0 < k ∧ k*B ∣ n*B^l.length ∧
      ∀ a x y, Row P B n l a x y → P (g a) (digit B k x) (digit B k y) := by
  induction l generalizing n with
  | nil => cases mem
  | cons f l ih =>
    rw [nextSize]
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨n,p,Int.dvd_mul_right _ _,fun _ _ _ h => h.1⟩
    · obtain ⟨k,u,v,w⟩ := ih (Int.mul_pos p big) m
      exact ⟨k,u,v,fun a x y h => w a x y h.2⟩

theorem change (big : 0 < B) (p : 0 < n) (h : Row P B n l a x y)
    (e : x % (n*B^l.length) = z % (n*B^l.length))
    (f : y % (n*B^l.length) = t % (n*B^l.length)) :
    Row P B n l a z t := by
  induction l generalizing n with
  | nil => trivial
  | cons g l ih =>
    rw [nextSize] at e f
    have d : n*B ∣ n*B*B^l.length := Int.dvd_mul_right _ _
    exact ⟨by rw [← digit_eq p e d, ← digit_eq p f d]; exact h.1,
           ih (Int.mul_pos p big) h.2 e f⟩

theorem extend (big : 0 < B) (p : 0 < n) (good : Total P B)
    (l : List (X → Y)) (a : X) (x y : Int) :
    ∃ u, u % n = x % n ∧ Row P B n l a u (y-u) := by
  induction l generalizing n x with
  | nil => exact ⟨x,rfl,True.intro⟩
  | cons g l ih =>
    obtain ⟨s,ok⟩ := good (g a) (x/n + (y-x)/n)
    let q := s - x/n
    let v := x + n*q
    have first : P (g a) (digit B n v) (digit B n (y-v)) := by
      unfold digit
      rw [show y-v = (y-x) + n*(-q) by rw [Int.mul_neg]; dsimp [v]; omega,
          show v = x+n*q from rfl, Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),
          Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)]
      rw [show x/n+q=s by unfold q; omega,
          show (y-x)/n + -q = x/n+(y-x)/n-s by unfold q; omega]
      exact ok
    obtain ⟨u,e,h⟩ := ih (Int.mul_pos p big) v
    have f : (y-u)%(n*B) = (y-v)%(n*B) := by
      rw [Int.sub_emod, e,← Int.sub_emod]
    refine ⟨u,?_,?_,h⟩
    · rw [project_eq e (Int.dvd_mul_right n B)]
      exact Int.add_mul_emod_self_left x n q
    · rw [digit_eq p e (Int.dvd_refl _), digit_eq p f (Int.dvd_refl _)]
      exact first

theorem solve (big : 0 < B) (good : Total P B)
    (l : List (X → Y)) (a : X) :
    ∀ r, ∃ s, Row P B 1 l a (s%(B^l.length)) ((r-s)%(B^l.length)) := by
  intro r
  obtain ⟨s,_,h⟩ := extend big (show (0:Int)<1 by decide) good l a 0 r
  exact ⟨s,change big (by decide) h (by simp) (by simp)⟩

end Row
end GSH.Polynomial

/-! ## Four colors and five pair tests -/

namespace GSH.Polynomial

/-- At a background digit the two ranges sum to [10,28]. -/
def U (u : Int) : Prop := (2 ≤ u ∧ u ≤ 6) ∨ u = 11
def V (v : Int) : Prop := v = 8 ∨ (13 ≤ v ∧ v ≤ 17)

/-- The four colors. At color zero the right digit is the index 0,...,9. -/
def single (c : Fin 4) (u v : Int) : Prop :=
  if c = 0 then 0 ≤ v ∧ v ≤ 9 ∧ v ≤ u ∧ u ≤ v+1
  else if c = 1 then U u ∧ V v
  else if c = 2 then u = 0
  else v = 0

theorem single_total : Total single 19 := by
  intro c r
  unfold single
  by_cases h : c = 0
  · refine ⟨(r%19+1)/2,?_⟩
    rw [if_pos h]
    omega
  simp only [if_neg h]
  by_cases k : c = 1
  · simp only [if_pos k,U,V]
    let t := if r%19 < 10 then r%19 + 19 else r%19
    by_cases s : t ≤ 14
    · exact ⟨t-8,by dsimp [t] at *; split at * <;> omega⟩
    by_cases s' : t ≤ 19
    · exact ⟨t-13,by dsimp [t] at *; split at * <;> omega⟩
    by_cases s'' : t ≤ 23
    · exact ⟨t-17,by dsimp [t] at *; split at * <;> omega⟩
    exact ⟨11,by dsimp [t] at *; split at * <;> omega⟩
  by_cases z : c = 2
  · exact ⟨0,by simp [z]⟩
  · exact ⟨r,by simp [k,z]⟩

theorem avoid {x y z t : Int} (hy : V y) (hz : U z)
    (a : t ≤ x) (b : x ≤ t+1) (h : Close 19 1 (x+y) (z+t)) : False := by
  obtain ⟨e,l,u,g⟩ := h
  unfold U at hz
  unfold V at hy
  omega

theorem avoidV {y : Int} (hy : V y) (h : Close 19 1 (0+y) (0+0)) : False := by
  obtain ⟨e,l,u,g⟩ := h
  unfold V at hy
  omega

theorem avoidU {x : Int} (hx : U x) (h : Close 19 1 (x+0) (0+0)) : False := by
  obtain ⟨e,l,u,g⟩ := h
  unfold U at hx
  omega

/-- Index the ten two-element subsets of a set of size five.
Entry i lists the indices of all pairs containing i. -/
def pairs : List (List Int) :=
  [[0,1,2,3],[0,4,5,6],[1,4,7,8],[2,5,7,9],[3,6,8,9]]

private theorem distinguish : ∀ i j : Fin 10, (i.val : Int) ≠ j.val →
    ∃ l ∈ pairs, (i.val : Int) ∈ l ∧ (j.val : Int) ∉ l := by
  decide

def color (l : List Int) (x : Fin 4 × Int) : Fin 4 :=
  if x.1 = 0 then (if x.2 ∈ l then 2 else 3) else x.1

def rows : List ((Fin 4 × Int) → Fin 4) := pairs.map color

theorem select {i j : Int} (il : 0 ≤ i) (iu : i ≤ 9) (jl : 0 ≤ j) (ju : j ≤ 9)
    (ne : i ≠ j) :
    ∃ g ∈ rows, g (0,i) = 2 ∧ g (0,j) = 3 ∧ ∀ p, g (1,p) = 1 := by
  obtain ⟨l,m,a,b⟩ := distinguish ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩
    (by dsimp; omega)
  have e : (i.toNat : Int) = i := by omega
  have f : (j.toNat : Int) = j := by omega
  simp only [e,f] at a b
  exact ⟨color l,List.mem_map.mpr ⟨l,m,rfl⟩,by simp [color,a],by simp [color,b],
    fun p => by simp [color]⟩
end GSH.Polynomial

/-! ## A block of six digits -/

namespace GSH.Polynomial

def base : Int := 19 * 19^rows.length

theorem base_value : base = 47045881 := by decide
theorem base_pos : 0 < base := by rw [base_value]; decide

def first (x : Int) := digit 19 1 x

def block (c : Fin 4) (x y : Int) : Prop :=
  single c (first x) (first y) ∧ Row single 19 19 rows (c, first y) x y

theorem block_total : Total block base := by
  intro c r
  have hp : (0:Int) < 19 := by decide
  obtain ⟨s,f⟩ := single_total c r
  obtain ⟨u,e,g⟩ := Row.extend hp hp single_total rows (c,(r-s)%19) s r
  have d : (19:Int) ∣ base := Int.dvd_mul_right _ _
  have v : (r-u)%19 = (r-s)%19 := by rw [Int.sub_emod,e,← Int.sub_emod]
  refine ⟨u,?_⟩
  have a : first (u%base) = s%19 := by
    unfold first digit
    rw [Int.ediv_one,Int.emod_emod_of_dvd _ d,e]
  have b : first ((r-u)%base) = (r-s)%19 := by
    unfold first digit
    rw [Int.ediv_one,Int.emod_emod_of_dvd _ d,v]
  unfold block
  rw [a,b]
  exact ⟨f,Row.change hp hp g (by simp [base]) (by simp [base])⟩

variable {x y z t x' y' z' t' : Int}

theorem initial (h : Close base 1 (x+y) (z+t)) :
    Close 19 1 (first x + first y) (first z + first t) :=
  carry (B:=19) (n:=1) (by decide)
    (by rw [Int.one_mul]; exact Int.dvd_mul_right _ _) h (.inl (by decide))

/-- The two selected labels are compared with two background labels. -/
theorem clash (a : block 0 x x') (b : block 1 y' y)
    (c : block 1 z z') (d : block 0 t' t)
    (h : Close base 1 (x+y) (z+t)) : False := by
  have ax : 0 ≤ first x' ∧ first x' ≤ 9 ∧ first x' ≤ first x ∧ first x ≤ first x' + 1 := a.1
  have dt : 0 ≤ first t ∧ first t ≤ 9 ∧ first t ≤ first t' ∧ first t' ≤ first t + 1 := d.1
  by_cases e : first x' = first t
  · have byy : U (first y') ∧ V (first y) := b.1
    have czz : U (first z) ∧ V (first z') := c.1
    exact avoid byy.2 czz.1 (by omega) (by omega) (initial h)
  obtain ⟨g,hg,f,j,w⟩ := select ax.1 ax.2.1 dt.1 dt.2.1 e
  obtain ⟨n,p,div,use⟩ := Row.reach (P:=single) (B:=19) (n:=19)
    (by decide) (by decide) hg
  have near := carry p div h (.inl (by decide))
  have aa := use _ _ _ a.2
  have bb := use _ _ _ b.2
  have cc := use _ _ _ c.2
  have dd := use _ _ _ d.2
  rw [f] at aa
  rw [w] at bb cc
  rw [j] at dd
  have z1 : digit 19 n x = 0 := aa
  have z2 : digit 19 n t = 0 := dd
  have t1 : U (digit 19 n y') ∧ V (digit 19 n y) := bb
  have t2 : U (digit 19 n z) ∧ V (digit 19 n z') := cc
  exact avoid t1.2 t2.1 (by omega) (by omega) near

theorem clashL (a : block 2 x x') (b : block 1 y' y)
    (c : block 2 z z') (d : block 3 t' t)
    (h : Close base 1 (x+y) (z+t)) : False := by
  have near := initial h
  have w : U (first y') ∧ V (first y) := b.1
  rw [show first x = 0 from a.1,show first z = 0 from c.1,show first t = 0 from d.1] at near
  exact avoidV w.2 near

theorem clashR (a : block 1 x x') (b : block 3 y' y)
    (c : block 2 z z') (d : block 3 t' t)
    (h : Close base 1 (x+y) (z+t)) : False := by
  have near := initial h
  have w : U (first x) ∧ V (first x') := a.1
  rw [show first y = 0 from b.1,show first z = 0 from c.1,show first t = 0 from d.1] at near
  exact avoidU w.1 near
end GSH.Polynomial

/-! ## Separation of arbitrary labels -/

namespace GSH.Polynomial

variable {A : Type}

def Universal (l : List (A → Fin 4)) : Prop :=
  ∀ a b c d : A, ∀ f : A → Fin 4, ∃ g ∈ l,
    g a = f a ∧ g b = f b ∧ g c = f c ∧ g d = f d

def left (l : List (A → Fin 4)) (a : A) (x : Int) : Prop :=
  ∃ x', Row block base 1 l a x x'

def right (l : List (A → Fin 4)) (a : A) (x : Int) : Prop :=
  ∃ x', Row block base 1 l a x' x

theorem separated {l : List (A → Fin 4)} (u : Universal l) (a b c d : A)
    {x y z t : Int} (ab : a ≠ b) (cd : c ≠ d)
    (hx : left l a x) (hy : right l b y) (hz : left l c z) (ht : right l d t)
    (h : Close (base^l.length) 1 (x+y) (z+t)) : (a,b) = (c,d) := by
  classical
  obtain ⟨x',ax⟩ := hx
  obtain ⟨y',by'⟩ := hy
  obtain ⟨z',cz⟩ := hz
  obtain ⟨t',dt⟩ := ht
  have test (f : A → Fin 4) :
      ∃ j : Int,
        block (f a) (digit base j x) (digit base j x') ∧
        block (f b) (digit base j y') (digit base j y) ∧
        block (f c) (digit base j z) (digit base j z') ∧
        block (f d) (digit base j t') (digit base j t) ∧
        Close base 1 (digit base j x + digit base j y)
                     (digit base j z + digit base j t) := by
    obtain ⟨g,m,e₁,e₂,e₃,e₄⟩ := u a b c d f
    obtain ⟨j,p,q,E⟩ := Row.reach (P:=block) (n:=1) base_pos (by decide) m
    rw [Int.one_mul] at q
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    exact ⟨j,E a _ _ ax,E b _ _ by',E c _ _ cz,E d _ _ dt,carry p q h (.inl (by decide))⟩
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · rw [bd]
    obtain ⟨_,e,f,g,i,j⟩ := test (fun q => if q = a then 2 else if q = b then 1 else 3)
    simp only [if_neg (Ne.symm ab), if_neg (Ne.symm cd), if_neg (Ne.symm bd)] at e f g i
    exact (clashL e f g i j).elim
  by_cases bd : b = d
  · subst d
    obtain ⟨_,e,f,g,i,j⟩ := test (fun q => if q = b then 3 else if q = a then 1 else 2)
    simp only [if_neg ab, if_neg cd, if_neg (Ne.symm ac)] at e f g i
    exact (clashR e f g i j).elim
  obtain ⟨_,e,f,g,i,j⟩ := test (fun q => if q = a ∨ q = d then 0 else 1)
  have e₁ : a = a ∨ a = d := .inl rfl
  have e₂ : ¬(b=a ∨ b=d) := fun h => h.elim (Ne.symm ab) bd
  have e₃ : ¬(c=a ∨ c=d) := fun h => h.elim (Ne.symm ac) cd
  have e₄ : d = a ∨ d = d := .inr rfl
  rw [if_pos e₁] at e
  rw [if_neg e₂] at f
  rw [if_neg e₃] at g
  rw [if_pos e₄] at i
  exact (clash e f g i j).elim

/-- Prepend the place of radix 2δ+1. The low left digits are all zero. -/
theorem lift {l : List (A → Fin 4)} (u : Universal l) (δ : Int) (p : 0 ≤ δ) :
    ∃ D : Cyclic.Separated A δ, D.m = (2*δ+1) * base^l.length := by
  let n := 2*δ+1
  let m := base^l.length
  have hn : 0 < n := by dsimp [n]; omega
  have hm : 0 < m := Int.pow_pos base_pos
  have h : 2*δ < n*m := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.le_of_lt hn)
    dsimp [n] at *
    omega
  refine ⟨⟨n*m,h,(fun a x => x%n=0 ∧ left l a (digit m n x)),
    (fun a y => right l a (digit m n y)),?_,?_⟩,rfl⟩
  · intro a t
    obtain ⟨s,hs⟩ := Row.solve base_pos block_total l a (t/n)
    let x := s%m
    have lo : 0 ≤ x := Int.emod_nonneg s (Int.ne_of_gt hm)
    have hi : x < m := Int.emod_lt_of_pos s hm
    have a₀ : digit m n (n*x) = x := by
      rw [digit, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hn),Int.emod_eq_of_lt lo hi]
    have a₁ : digit m n (t-n*x) = (t/n-s)%m := by
      unfold digit
      rw [show t - n*x = t + n*(-x) by rw [Int.mul_neg]; omega,
          Int.add_mul_ediv_left _ _ (Int.ne_of_gt hn),
          show t/n + -x = t/n - s%m from rfl,Int.sub_emod_emod]
    refine ⟨n*x,Int.mul_nonneg (Int.le_of_lt hn) lo,
      Int.mul_lt_mul_of_pos_left hi hn,⟨Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _),?_⟩,?_⟩
    · rw [a₀]
      exact ⟨_,hs⟩
    · change right l a (digit m n (t-n*x))
      rw [a₁]
      exact ⟨_,hs⟩
  · intro a b c d x y z t ab cd hx hy hz ht h
    apply separated u a b c d ab cd hx.2 hy hz.2 ht
    exact carry hn (Int.dvd_refl _) h (.inr ⟨by dsimp [n]; omega,hx.1.trans hz.1.symm⟩)
end GSH.Polynomial

/-! ## Size of the modulus -/

namespace GSH.Polynomial

variable {A : Type}

/-- An exponential bound in the bit length of the list size. -/
theorem bit_bound (l : List A) (all : ∀ x, x ∈ l) (n : Nat) (size : l.length ≤ 2^n)
    (δ : Int) (hδ : 0 ≤ δ) :
    ∃ (D : Cyclic.Separated A δ) (k : Nat), k ≤ 256*(4*n+9) ∧
       D.m = (2*δ+1) * 19^(6*k) := by
  obtain ⟨f,hf,u⟩ := maps l all n size
  obtain ⟨D,e⟩ := lift (l:=f) u δ hδ
  refine ⟨D,f.length,hf,?_⟩
  have eq (r : Nat) : base^r = 19^(6*r) := by
    induction r with
    | zero => rw [Nat.mul_zero,Int.pow_zero,Int.pow_zero]
    | succ r ih =>
      rw [Nat.mul_succ,Int.pow_add 19 (6*r) 6,Int.pow_succ,ih,show base = 19^6 by decide]
  rw [e,eq]

private theorem ceiling (t : Nat) : ∃ n : Nat, t ≤ 2^n ∧ 2^n ≤ 2*t+1 := by
  induction t with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ t ih =>
    obtain ⟨n,le,up⟩ := ih
    by_cases yes : t+1 ≤ 2^n
    · exact ⟨n,yes,by omega⟩
    · have one : 0 < 2^n := Nat.pow_pos (by decide)
      exact ⟨n+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

def bound (t : Nat) := 2^59904 * (2*t+1)^26624

private theorem numbers {n t k : Nat} (h : 2^n ≤ 2*t+1) (g : k ≤ 256*(4*n+9)) :
    (19:Nat)^(6*k) ≤ bound t := by
  rw [Nat.pow_mul]
  have base_le : (19:Nat)^6 ≤ 2^26 := by decide
  have p := Nat.pow_le_pow_left base_le k
  rw [← Nat.pow_mul 2 26 k] at p
  have bigger : 26*k ≤ 59904 + n*26624 := by omega
  have m := Nat.le_trans p (Nat.pow_le_pow_right (by decide) bigger)
  rw [Nat.pow_add, Nat.pow_mul 2 n] at m
  unfold bound
  have mul (c : Nat) : c * (2^n)^26624 ≤ c * (2*t+1)^26624 :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left h 26624)
  generalize 2^59904 = C at m ⊢
  exact Nat.le_trans m (mul C)

/-- A cyclic coordinate of polynomial order, with arbitrary tolerance. -/
theorem polynomial_separation (l : List A) (all : ∀ x, x ∈ l) (δ : Int) (hδ : 0 ≤ δ) :
    ∃ D : Cyclic.Separated A δ,
      D.m ≤ (2*δ+1) * (bound l.length : Int) := by
  obtain ⟨n,lower,upper⟩ := ceiling l.length
  obtain ⟨D,k,hk,e⟩ := bit_bound l all n lower δ hδ
  refine ⟨D,?_⟩
  rw [e]
  have h := Int.ofNat_le.mpr (numbers upper hk)
  rw [Int.natCast_pow] at h
  exact Int.mul_le_mul_of_nonneg_left h (by omega)

#print GSH.Cyclic.Separated
#print bound
#check bit_bound
#check polynomial_separation
#print axioms bit_bound
#print axioms polynomial_separation
end GSH.Polynomial
