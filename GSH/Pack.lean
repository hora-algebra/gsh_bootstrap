module

public import GSH.Layer
public import GSH.Counting

@[expose] public section

/-!
Pack signed ordinary digits into integers, retaining the tolerance of the
report. There is no condition of compatibility on the two tags. The result
also proves same-side uniqueness for all tags with nonempty opposite side.
-/

set_option autoImplicit false
namespace GSH.Pack

variable {I : Type} {r δ : Int}

structure Base (I : Type) where
  B : I → Int
  pos : ∀ i, 0 < B i

variable (b : Base I)
abbrev Vec (I : Type) := I → Int

def order : List I → Int
  | [] => 1
  | i::l => b.B i * order l

def value (x : Vec I) : List I → Int
  | [] => 0
  | i::l => x i + b.B i * value x l

def unpack [DecidableEq I] : List I → Int → Vec I
  | [], _ => fun _ => 0
  | i::l, z => fun j => if j=i then z % b.B i else unpack l (z / b.B i) j

theorem order_pos (l : List I) : 0 < order b l := by
  induction l with
  | nil => exact Int.zero_lt_one
  | cons i l h => exact Int.mul_pos (b.pos i) h

theorem add (x y : Vec I) (l : List I) :
    value b (fun i => x i+y i) l = value b x l + value b y l := by
  induction l with
  | nil => rfl
  | cons i l h => simp only [value,h]; grind

theorem signed {x : Vec I} (h : ∀ i, Signed (b.B i) (x i)) (l : List I) :
    Signed (order b l) (value b x l) := by
  induction l with
  | nil => simp [order,value,Signed]
  | cons i l ih =>
    obtain ⟨lo,hi⟩ := h i
    unfold Signed at *
    have e₁ := Int.mul_le_mul_of_nonneg_left
      (show 1-order b l ≤ value b x l by omega) (Int.le_of_lt (b.pos i))
    have e₂ := Int.mul_le_mul_of_nonneg_left
      (show value b x l ≤ order b l-1 by omega) (Int.le_of_lt (b.pos i))
    simp only [order,value]
    grind

theorem valid {x : Vec I} (h : ∀ i, Digit (b.B i) (x i)) (l : List I) :
    Digit (order b l) (value b x l) := by
  have a := signed b (x:=x)
    (fun i => by have := b.pos i; obtain ⟨l,u⟩ := h i; unfold Signed; omega) l
  refine ⟨?_,a.2⟩
  clear a
  induction l with
  | nil => exact Int.le_refl 0
  | cons i l ih =>
    exact Int.add_nonneg (h i).1 (Int.mul_nonneg (Int.le_of_lt (b.pos i)) ih)

theorem split {w v B K : Int} (p : 0 < B) (eq : w % (B*K) = v % (B*K)) :
    w % B = v % B ∧ w / B % K = v / B % K := by
  obtain ⟨q,hq⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  rw [Int.mul_assoc] at hq
  rw [show w=v+B*(K*q) by omega,Int.add_mul_emod_self_left,
    Int.add_mul_ediv_left _ _ (Int.ne_of_gt p), Int.add_mul_emod_self_left]
  exact ⟨rfl,rfl⟩

theorem carry {x y e B : Int} (p : 0 < B) (a : 2 ≤ δ) (u : Signed B x)
    (v : Signed B y) (l : -δ ≤ e) (h : e ≤ δ) :
    -δ ≤ (x+y+e) / B ∧ (x+y+e) / B ≤ δ := by
  have f := Int.mul_le_mul_of_nonneg_left (show 2 ≤ δ from a)
    (show 0 ≤ B-1 by omega)
  unfold Signed at *
  constructor
  · rw [Int.le_ediv_iff_mul_le p]
    grind
  · suffices (x+y+e) / B < δ+1 by omega
    rw [Int.ediv_lt_iff_lt_mul p]
    grind

section
variable [DecidableEq I] {i : I} {l : List I} {x y : Vec I}

theorem unpack_valid (l : List I) (z : Int) (i : I) :
    Digit (b.B i) (unpack b l z i) := by
  induction l generalizing z with
  | nil => exact ⟨Int.le_refl _,b.pos _⟩
  | cons j l ih =>
    by_cases e : i=j
    · subst j
      simp only [unpack,↓reduceIte]
      exact ⟨Int.emod_nonneg _ (Int.ne_of_gt (b.pos _)),Int.emod_lt_of_pos _ (b.pos _)⟩
    · simp only [unpack,e,↓reduceIte]
      apply ih

theorem unpack_unique (l : List I) {z : Int} (h : ∀ i, Digit (b.B i) (x i))
    (eq : value b x l % order b l = z % order b l) (hi : i ∈ l) :
    unpack b l z i = x i := by
  induction l generalizing z with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨e,f⟩ := split (b.pos j) (K:=order b l)
      (w:=x j + b.B j * value b x l) eq
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (h j).1 (h j).2] at e
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt (b.pos j)),
        Int.ediv_eq_zero_of_lt (h j).1 (h j).2,Int.zero_add] at f
    rw [unpack]
    by_cases a : i=j
    · subst j
      simp [e]
    · simp only [a,↓reduceIte]
      exact ih f ((List.mem_cons.mp hi).resolve_left a)

theorem unpack_value {l : List I} (nd : l.Nodup) {z : Int} (h : Digit (order b l) z) :
    value b (unpack b l z) l = z := by
  induction l generalizing z with
  | nil => simp only [order,Digit] at h; simp only [value]; omega
  | cons j l ih =>
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp nd
    have h₁ : Digit (order b l) (z/b.B j) := by
      refine ⟨Int.ediv_nonneg h.1 (Int.le_of_lt (b.pos j)),?_⟩
      rw [Int.ediv_lt_iff_lt_mul (b.pos _),Int.mul_comm]
      exact h.2
    have ext {α : Vec I} {β : Vec I} {s : List I} (e : ∀ i ∈ s, α i = β i) :
        value b α s = value b β s := by
      clear nj ih h h₁ nd
      induction s with
      | nil => rfl
      | cons i s t =>
        rw [value,value,e i (.head _), t (fun k hk => e k (.tail _ hk))]
    have eq : value b (unpack b (j::l) z) l = value b (unpack b l (z/b.B j)) l :=
      ext fun i hi => by simp [unpack,show i ≠ j from fun hi' => nj (hi' ▸ hi)]
    rw [value,eq,ih nd h₁]
    simp only [unpack,↓reduceIte,Int.emod_add_mul_ediv]

theorem nearby {z : Int} (a : 2 ≤ δ) (u : ∀ i, Signed (b.B i) (x i))
    (v : ∀ i, Signed (b.B i) (y i))
    (c : Close (order b l) δ (value b x l + value b y l) z)
    (hi : i ∈ l) : Close (b.B i) δ (x i+y i) (unpack b l z i) := by
  induction l generalizing z with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨e,lo,up,eq⟩ := c
    have E : (x j+y j+e + b.B j * (value b x l + value b y l)) % (b.B j * order b l) =
        z % (b.B j * order b l) := by
      rw [← show value b x (j::l)+value b y (j::l)+e =
        x j+y j+e+b.B j*(value b x l+value b y l) by simp only [value]; grind]
      exact eq
    obtain ⟨e₁,e₂⟩ := split (b.pos j) E
    rw [Int.add_mul_emod_self_left] at e₁
    rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt (b.pos j)),Int.add_comm] at e₂
    by_cases p : i=j
    · subst j
      simp only [unpack,↓reduceIte]
      exact ⟨e,lo,up,e₁.trans (Int.emod_emod ..).symm⟩
    · obtain ⟨g,h⟩ := carry (b.pos j) a (u j) (v j) lo up
      simp only [unpack,p,↓reduceIte]
      exact ih ⟨_,g,h,e₂⟩ ((List.mem_cons.mp hi).resolve_left p)

end
end GSH.Pack
