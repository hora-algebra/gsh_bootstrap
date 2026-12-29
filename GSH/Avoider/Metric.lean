module

public import GSH.Avoider.Sums

@[expose] public section

/-!
The density and the modified distance of §6.2. Site sets are
extended past the word in Words.lean. This allows every default
search to terminate. Effects of the extension are excluded by
separate raw-length bounds.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section

structure Chart (_ : Scale) (M V : Type) where
  site : Nat → Prop
  theta : Nat → Nat
  signal : Nat → Signal M V
  product : Nat → Nat → M

namespace Chart
variable {M V : Type} {d : Scale} (C : Chart d M V)
  {p q x y z θ φ a b i j k : Nat}

def lit (x : Nat) := ∃ i, x≤i ∧ i≤x+3*d.R ∧ C.site i
def cost (x : Nat) := count C.lit 0 x
def dist (θ j : Nat) := (min j (θ+d.lead)-θ) + count C.lit (θ+d.lead) j
def endAt (x : Nat) := C.theta x+2*d.H

structure Valid : Prop where
  spaced : ∀ p q, C.site p → C.site q → p<q → p+d.g≤q
  dense : ∀ i, ∃ p, C.site p ∧ i≤p ∧ p≤i+3*d.gap
  tick : ∀ p, C.site p → p≤C.theta p ∧ C.theta p≤p+2*d.H

theorem monotone (order : x≤y) : C.cost x≤C.cost y := count.le _ _ order
theorem between (order : x≤y) : C.cost y=C.cost x+count C.lit x y :=
  count.split _ (Nat.zero_le _) order

theorem maxSlope (order : x≤y) : C.cost y≤C.cost x+(y-x) := by
  rw [C.between order]
  have := count.bound C.lit x y
  omega

theorem last (C : Chart d M V) (q : Nat) (site : C.site q)
    (early : x+k≤q) (short : k≤3*d.R) : C.cost x+k≤C.cost q := by
  have earlier := C.monotone (show x≤q-k by omega)
  have active : count C.lit (q-k) q=q-(q-k) :=
    count.full (fun i l r => ⟨q,by omega,by omega,site⟩)
  rw [C.between (show q-k≤q by omega),active]
  omega

theorem step (site : C.site q) (early : x+d.g≤q) : C.cost x+d.g≤C.cost q :=
  C.last q site early (by have := d.source; omega)

theorem waiting {q : Nat} (order : x ≤ q)
    (none : ∀ i, x≤i → i<q → ¬C.site i) : C.cost q≤C.cost x+3*d.R := by
  by_cases close : q≤x+3*d.R
  · have := C.maxSlope order
    omega
  have first : count C.lit x (q-3*d.R)=0 := by
    apply count.none
    rintro i l r ⟨k,lo,hi,hit⟩
    exact none k (by omega) (by omega) hit
  have := C.between (show x≤q-3*d.R by omega)
  have := C.maxSlope (show q-3*d.R≤q by omega)
  omega

theorem near (short : j≤θ+d.lead) : C.dist θ j=j-θ := by
  unfold dist
  rw [Nat.min_eq_left short,count.empty short,Nat.add_zero]

theorem far (long : θ+d.lead≤j) :
    C.dist θ j+C.cost (θ+d.lead)=d.lead+C.cost j := by
  rw [C.between long]
  unfold dist
  rw [Nat.min_eq_right long]
  omega

theorem short (θ j : Nat) : C.dist θ j≤j-θ := by
  have := count.bound C.lit (θ+d.lead) j
  unfold dist
  omega

theorem grow (C : Chart d M V) (order : i≤j) :
    C.dist θ i≤C.dist θ j ∧ C.dist θ j≤C.dist θ i+(j-i) := by
  by_cases l : j≤θ+d.lead
  · rw [C.near (Nat.le_trans order l),C.near l]
    omega
  have atJ := C.far (show θ+d.lead≤j by omega)
  by_cases r : θ+d.lead≤i
  · have := C.far r
    have := C.monotone order
    have := C.maxSlope order
    omega
  have := C.monotone (show θ+d.lead≤j by omega)
  have := C.maxSlope (show θ+d.lead≤j by omega)
  rw [C.near (by omega)]
  omega

theorem displacement (order : θ≤φ) (j : Nat) :
    C.dist φ j≤C.dist θ j ∧ C.dist θ j≤C.dist φ j+(φ-θ) := by
  by_cases early : j≤θ+d.lead
  · rw [C.near early,C.near (θ:=φ) (by omega)]
    omega
  have := C.far (show θ+d.lead≤j by omega)
  by_cases late : φ+d.lead≤j
  · have := C.far late
    have := C.monotone (show θ+d.lead≤φ+d.lead by omega)
    have := C.maxSlope (show θ+d.lead≤φ+d.lead by omega)
    omega
  have := C.monotone (show θ+d.lead≤j by omega)
  have := C.maxSlope (show θ+d.lead≤j by omega)
  rw [C.near (θ:=φ) (by omega)]
  omega

theorem controlled (lo : θ≤φ+k) (hi : φ≤θ+k) :
    C.dist θ j≤C.dist φ j+k ∧ C.dist φ j≤C.dist θ j+k := by
  rcases Nat.le_total θ φ with h|h
  · have := C.displacement h j
    omega
  · have := C.displacement h j
    omega

theorem metric (lo : p≤θ) (hi : θ≤p+2*d.H) (past : p≤j) :
    C.cost j ≤ C.cost p+C.dist θ j+2*d.R ∧
    C.cost p+C.dist θ j ≤ C.cost j+2*d.R := by
  have space : d.lead+2*d.H≤2*d.R := by
    have := d.width
    unfold Scale.lead Scale.R
    omega
  by_cases late : θ+d.lead≤j
  · have := C.far late
    have := C.monotone (show p≤θ+d.lead by omega)
    have := C.maxSlope (show p≤θ+d.lead by omega)
    omega
  have := C.monotone past
  have := C.maxSlope past
  rw [C.near (by omega)]
  omega

namespace Valid
variable {C} (ok : C.Valid)
include ok

theorem gap (left : C.site x) (right : C.site y) (order : x<y) :
    C.cost x+d.g≤C.cost y := C.step right (ok.spaced _ _ left right order)

theorem after (left : C.site x) (right : C.site y) (order : x<y) : C.endAt x≤y := by
  have := ok.spaced x y left right order
  have := (ok.tick x left).2
  have := d.width
  unfold endAt
  omega

theorem comparison (live : C.site p) (future : p≤j) :
    C.cost j ≤ C.cost p+C.dist (C.theta p) j+2*d.R ∧
    C.cost p+C.dist (C.theta p) j ≤ C.cost j+2*d.R :=
  C.metric (ok.tick _ live).1 (ok.tick _ live).2 future

theorem amount (n p : Nat) :
    C.cost p+n*d.g≤C.cost (p+4*d.gap*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q,site,lo,hi⟩ := ok.dense (p+4*d.gap*n+d.g)
    have := C.step site lo
    have order : q≤p+4*d.gap*(n+1) := by
      have := d.source
      rw [Nat.mul_succ]
      omega
    have := C.monotone order
    rw [Nat.succ_mul]
    omega

/-- 200G of measured distance is covered before L/10 letters.
This estimate has enough slack for artificial head and end gaps. -/
theorem many (p : Nat) : C.cost p+200*d.G≤C.cost (p+d.L/10) := by
  have raw : p+4*d.gap*200000000000000≤p+d.L/10 := by
    unfold Scale.L
    omega
  have := C.monotone raw
  have := ok.amount 200000000000000 p
  unfold Scale.G Scale.R
  omega

theorem close (cost : C.cost y≤C.cost x+150*d.G) : y<x+d.L/10 := by
  apply Nat.lt_of_not_le
  intro far
  have := C.monotone far
  have := ok.many x
  have := d.scale
  omega
end Valid
end Chart
end
end GSH.Avoider
