module

public import GSH.Pack

@[expose] public section

/-!
An interface at the level of digit tuples and the signed integer interface
of Lemma 2.1. The conversion proves the bounds, the extra top digit, the
validity of the report and the uniqueness on either side. The type D can
include any additional copy number.
-/

set_option autoImplicit false
namespace GSH
open Pack
abbrev Answer (C : Type) := Option (C × C)

def omits {C : Type} (p : Answer C) (a : C) : Prop :=
  ∀ b, p ≠ some (a,b) ∧ p ≠ some (b,a)

def valSum {I : Type} (x y : Vec I) : Vec I := fun i => x i + y i

structure Tuples (E D : Type) (δ : Int) (k : Nat) where
  C : Type
  T : Type
  I : Type
  tags : Listed T
  seq : List I
  nd : seq.Nodup
  all : ∀ i, i ∈ seq
  base : Base I
  primary : C → E
  label : T → C
  aux : T → D
  claim : T → Answer C
  read : Vec I → Answer C
  L : T → Vec I → Prop
  R : T → Vec I → Prop
  lb : ∀ {t x}, L t x → ∀ i, Signed (base.B i) (x i)
  rb : ∀ {t y}, R t y → ∀ i, Signed (base.B i) (y i)
  agree : ∀ {t x y}, L t x → R t y →
    (∀ i, Digit (base.B i) (x i+y i)) ∧ read (valSum x y) = claim t ∧
      omits (claim t) (label t)
  cross : ∀ {t u x y z}, t ≠ u → L t x → R u y →
    (∀ i, Close (base.B i) δ (x i+y i) (z i)) → read z = some (label t,label u)
  cover : ∀ (z : Vec I), (∀ i, Digit (base.B i) (z i)) →
    ∀ (e : E) (d : D) (js : List I), js.length ≤ k →
    ∃ t x y, primary (label t)=e ∧ aux t=d ∧ L t x ∧ R t y ∧ valSum x y=z ∧
      ∀ i ∈ js, ∀ x', L t x' → x' i=x i

structure Report (E D : Type) (r : Int) (k : Nat) where
  T : Type
  X : Type
  Y : Type
  I : Type
  tags : Listed T
  positions : Listed I
  N : Int
  pos : 0 < N
  primary : T → E
  aux : T → D
  claim : T → Answer E
  P : Int → Answer E
  periodic : ∀ z, P (z%N)=P z
  L : T → X → Prop
  R : T → Y → Prop
  left : X → Int
  right : Y → Int
  leftDigit : X → I → Int
  rightDigit : Y → I → Int
  totalDigit : Int → I → Int
  lb : ∀ {t x}, L t x → Digit N (left x)
  rb : ∀ {t y}, R t y → Signed N (right y)
  agree : ∀ {t x y}, L t x → R t y → Digit N (left x+right y) ∧
    P (left x+right y) = claim t ∧
    (∀ i, totalDigit (left x+right y) i = leftDigit x i+rightDigit y i)
  cross : ∀ {t u x y z}, t ≠ u → L t x → R u y →
    Close N r (left x+right y) z → P z = some (primary t,primary u)
  cover : ∀ z, Digit N z → ∀ (e : E) (d : D) (js : List I), js.length ≤ k →
    ∃ t x y, primary t=e ∧ aux t=d ∧ L t x ∧ R t y ∧ left x+right y=z ∧
      ∀ i ∈ js, ∀ x', L t x' → leftDigit x' i=leftDigit x i
  uniqueL : ∀ {t u x x'}, L t x → L u x' → Close N r (left x) (left x') → t=u
  uniqueR : ∀ {t u y y'}, R t y → R u y' → Close N r (right y) (right y') → t=u

namespace Tuples
variable {E D : Type} {r δ : Int} {k : Nat} (G : Tuples E D δ k)
abbrev X := Vec G.I
abbrev Y := Vec G.I × Int

def W := order G.base G.seq
def N := 5*G.W
def U (x : G.X) := G.W + value G.base x G.seq
def V (y : G.Y) := value G.base y.1 G.seq + G.W * (y.2-1)
def testL (t : G.T) (x : G.X) := G.L t x ∧ ∃ y, G.R t y
def testR (t : G.T) (y : G.Y) := G.R t y.1 ∧ Digit 5 y.2 ∧ ∃ x, G.L t x
def forget (p : Answer G.C) : Answer E := p.map fun q => (G.primary q.1,G.primary q.2)

theorem wpos : 0 < G.W := order_pos .. 
theorem npos : 0 < G.N := by have := G.wpos; unfold N; omega

variable {G} {t u : G.T} {x x' : G.X} {y y' : G.Y} {z : Int}

theorem lb' (h : G.testL t x) : Digit G.N (G.U x) := by
  have e : Signed G.W (value G.base x G.seq) := signed _ (G.lb h.1) _
  unfold Digit N U
  unfold Signed at e
  omega

theorem rb' (h : G.testR t y) : Signed G.N (G.V y) := by
  have e : Signed G.W (value G.base y.1 G.seq) := signed _ (G.rb h.1) _
  obtain ⟨l,u⟩ := h.2.1
  have a := Int.mul_le_mul_of_nonneg_left (show -1 ≤ y.2-1 by omega) (Int.le_of_lt G.wpos)
  have b := Int.mul_le_mul_of_nonneg_left (show y.2-1 ≤ 3 by omega) (Int.le_of_lt G.wpos)
  unfold Signed N V
  unfold Signed at e
  grind

theorem sum_val (x : G.X) (y : G.Y) :
    G.U x + G.V y = value G.base (valSum x y.1) G.seq + G.W*y.2 := by
  unfold valSum U V
  rw [Pack.add]
  grind

theorem range (h : G.testL t x) (g : G.testR t y) :
    Digit G.N (G.U x+G.V y) ∧ (G.U x+G.V y) / G.W = y.2 := by
  obtain ⟨l,u⟩ := g.2.1
  have a := Int.mul_nonneg (Int.le_of_lt G.wpos) l
  have b := Int.mul_le_mul_of_nonneg_left (show y.2 ≤ 4 by omega) (Int.le_of_lt G.wpos)
  have c : Digit G.W (value G.base (valSum x y.1) G.seq) :=
    valid _ (x:=valSum x y.1) (G.agree h.1 g.1).1 _
  rw [sum_val]
  refine ⟨?_,((Int.ediv_emod_unique G.wpos).mpr ⟨rfl,c⟩).1⟩
  unfold Digit N
  unfold Digit at c
  grind

section
variable [DecidableEq G.I]

def seen (G : Tuples E D δ k) [DecidableEq G.I] (z : Int) :=
  unpack G.base G.seq (z%G.N)

def full (G : Tuples E D δ k) [DecidableEq G.I] (z : Int) :=
  G.read (G.seen z)

theorem seen_total (h : G.testL t x) (g : G.testR t y) :
    G.seen (G.U x+G.V y) = valSum x y.1 := by
  funext i
  apply unpack_unique G.base G.seq (x:=valSum x y.1) (G.agree h.1 g.1).1 _ (G.all i)
  have d := (range h g).1
  rw [Int.emod_eq_of_lt d.1 d.2,sum_val]
  exact (Int.add_mul_emod_self_left ..).symm

theorem authorized (h : G.testL t x) (g : G.testR t y) :
    G.full (G.U x+G.V y) = G.claim t ∧ omits (G.claim t) (G.label t) := by
  rw [full,seen_total h g]
  exact (G.agree h.1 g.1).2

theorem different (p : 2 ≤ δ) (q : r ≤ δ) (n : t ≠ u)
    (h : G.testL t x) (g : G.testR u y)
    (c : Close G.N r (G.U x+G.V y) z) :
    G.full z = some (G.label t,G.label u) := by
  apply G.cross n h.1 g.1
  intro i
  apply nearby G.base p (G.lb h.1) (G.rb g.1) _ (G.all i)
  have dvd : G.W ∣ G.N := Int.dvd_mul_left ..
  have h₁ : (G.U x+G.V y) % G.W =
      (value G.base x G.seq + value G.base y.1 G.seq) % G.W := by
    rw [sum_val,Int.add_mul_emod_self_left]; exact congrArg (· % G.W) (Pack.add ..)
  have h₂ := (c.reduce dvd).of_mod h₁ (Int.emod_emod_of_dvd z dvd).symm
  obtain ⟨e,a,b,e₀⟩ := h₂
  exact ⟨e,by omega,by omega,e₀⟩

theorem unique_left (p : 2 ≤ δ) (q : r ≤ δ) (h : G.testL t x) (g : G.testL u x')
    (c : Close G.N r (G.U x) (G.U x')) : t=u := by
  apply Classical.byContradiction
  intro n
  obtain ⟨y,hy⟩ := h.2
  have m : G.testR t (y,0) := ⟨hy,by simp [Digit],x,h.1⟩
  have e := different p q (Ne.symm n) g m (c.symm.add_right _)
  obtain ⟨a,b⟩ := authorized h m
  exact (b _).2 (a.symm.trans e)

theorem unique_right (p : 2 ≤ δ) (q : r ≤ δ) (h : G.testR t y) (g : G.testR u y')
    (c : Close G.N r (G.V y) (G.V y')) : t=u := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x,hx⟩ := h.2.2
  have m : G.testL t x := ⟨hx,y.1,h.1⟩
  have k := c.symm.add_right (G.U x)
  rw [Int.add_comm (G.V y'),Int.add_comm (G.V y)] at k
  have e := different p q n m g k
  obtain ⟨a,b⟩ := authorized m h
  exact (b _).1 (a.symm.trans e)

end

theorem positions_covered {α : Type} {l : List α} (h : ∀ i, i ∈ l) :
    Listed (Option α) := by
  refine ⟨none :: l.map some, ?_⟩
  intro i
  cases i <;> simp [h]

def get (G : Tuples E D δ k) [DecidableEq G.I] (z : Int) : Option G.I → Int
  | none => (z%G.N)/G.W
  | some i => G.seen z i

def fstDig (G : Tuples E D δ k) (x : G.X) : Option G.I → Int
  | none => 1
  | some i => x i

def sndDig (G : Tuples E D δ k) (y : G.Y) : Option G.I → Int
  | none => y.2 - 1
  | some i => y.1 i

noncomputable def asReport (G : Tuples E D δ k) (p : 2 ≤ δ) (q : r ≤ δ) :
    Report E D r k := by
  classical
  refine { T := G.T, X := G.X, Y := G.Y, I := Option G.I
           tags := G.tags, positions := positions_covered G.all
           N := G.N, pos := G.npos, primary := fun u => G.primary (G.label u)
           aux := G.aux, claim := fun u => G.forget (G.claim u)
           P := fun z => G.forget (G.full z)
           periodic := by simp only [full,seen,Int.emod_emod,implies_true]
           L := G.testL, R := G.testR, left := G.U, right := G.V
           leftDigit := G.fstDig, rightDigit := G.sndDig, totalDigit := G.get
           lb := lb', rb := rb'
           agree := ?_, cross := ?_, cover := ?_
           uniqueL := unique_left p q, uniqueR := unique_right p q }
  · intro t x y h g
    obtain ⟨d,e⟩ := range h g
    refine ⟨d,congrArg G.forget (authorized h g).1,?_⟩
    intro i
    cases i with
    | none =>
      simp only [get,fstDig,sndDig,Int.emod_eq_of_lt d.1 d.2,e]
      omega
    | some i => simp only [get,fstDig,sndDig,seen_total h g,valSum]
  · intro t u x y z n h g c
    rw [different p q n h g c]
    rfl
  · intro z hz e d js length
    let l := js.filterMap id
    have le : l.length ≤ k := Nat.le_trans (List.length_filterMap_le _ _) length
    let v := unpack G.base G.seq (z%G.W)
    obtain ⟨t,x,y,a,b,h,g,eq,fixed⟩ := G.cover v (unpack_valid G.base G.seq _) e d l le
    have top : Digit 5 (z/G.W) :=
      ⟨Int.ediv_nonneg hz.1 (Int.le_of_lt G.wpos), (Int.ediv_lt_iff_lt_mul G.wpos).mpr hz.2⟩
    refine ⟨t,x,(y,z/G.W),a,b,⟨h,y,g⟩,⟨g,top,x,h⟩,?_,?_⟩
    · rw [sum_val]
      have valid : Digit (order G.base G.seq) (z%G.W) :=
        ⟨Int.emod_nonneg _ (Int.ne_of_gt G.wpos),Int.emod_lt_of_pos _ G.wpos⟩
      simp only [eq,v,unpack_value G.base G.nd valid,Int.emod_add_mul_ediv]
    · intro j hj x' h'
      cases j with
      | none => rfl
      | some i => exact fixed i (List.mem_filterMap.mpr ⟨_,hj,rfl⟩) x' h'.1

end Tuples
end GSH
