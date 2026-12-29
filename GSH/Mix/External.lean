module

public import GSH.Mix.Filters

@[expose] public section

/-!
Polynomial address digits. Each nonblank passive identifier is present
in one coordinate. At a coordinate with n names use scaled copies of
i (2n²+1)+i², for ranks i from 1 to n, and rank zero for absence.
-/

set_option autoImplicit false
namespace GSH.Mix.External
open GSH.Mix.Carry

def pitch (n : Int) := 2*(n*n)+1
def code (n i : Int) := pitch n*i+i*i
def unit (δ : Int) := 20*(δ+1)+1
def addr (δ n i : Int) := unit δ * code n i
def base (δ n : Int) := 4*addr δ n n+unit δ+1

variable {n i j k l δ x y a b : Int}

theorem unit_pos (p : 0≤δ) : 0<unit δ := by unfold unit; omega

theorem bounds (lo : 0≤i) (hi : i≤n) :
    0≤i*i ∧ i*i≤n*n :=
  ⟨Int.mul_nonneg lo lo,Int.mul_le_mul hi hi lo (by omega)⟩

theorem code_range (lo : 0≤i) (hi : i≤n) :
    0≤code n i ∧ code n i≤code n n := by
  have sq := bounds lo hi
  have up : 0≤pitch n := by unfold pitch; omega
  have := Int.mul_nonneg up lo
  have := Int.mul_le_mul_of_nonneg_left hi up
  unfold code
  omega

theorem addr_range (p : 0≤δ) (lo : 0≤i) (hi : i≤n) :
    0≤addr δ n i ∧ addr δ n i≤addr δ n n := by
  have h := code_range lo hi
  have u := Int.le_of_lt (unit_pos p)
  exact ⟨Int.mul_nonneg u h.1,Int.mul_le_mul_of_nonneg_left h.2 u⟩

theorem base_range (p : 0≤δ) (lo : 0≤i) (hi : i≤n) :
    0≤addr δ n i ∧ addr δ n i<base δ n := by
  have := addr_range p lo hi
  have := unit_pos p
  unfold base
  omega

theorem spaced {t m r : Int} (pos : 0≤m) (gap : r<m)
    (lo : -r≤t*m) (hi : t*m≤r) : t=0 := by
  by_cases small : t<0
  · have := Int.mul_le_mul_of_nonneg_right (show t≤ -1 by omega) pos
    omega
  by_cases high : 0<t
  · have := Int.mul_le_mul_of_nonneg_right (show 1≤t by omega) pos
    omega
  omega

theorem unique_diff (a : 0≤i ∧ i≤n) (b : 0≤j ∧ j≤n)
    (c : 0≤k ∧ k≤n) (f : 0≤l ∧ l≤n)
    (eq : code n i-code n j = code n k-code n l) :
    (i=j ∧ k=l) ∨ (i=k ∧ j=l) := by
  have si := bounds a.1 a.2
  have sj := bounds b.1 b.2
  have sk := bounds c.1 c.2
  have sl := bounds f.1 f.2
  have linear : i-j-(k-l)=0 := by
    apply spaced (m:=pitch n) (r:=2*(n*n)) (by unfold pitch;omega) (by unfold pitch;omega)
    all_goals
      rw [Int.mul_comm (_-_) _,Int.mul_sub,Int.mul_sub,Int.mul_sub]
      unfold code at eq
      omega
  by_cases same : i=j
  · exact Or.inl ⟨same,by omega⟩
  have path : i-j=k-l := by omega
  have lin : pitch n*i-pitch n*j=pitch n*k-pitch n*l := by
    rw [←Int.mul_sub,←Int.mul_sub,path]
  unfold code at eq
  have sq : i*i-j*j=k*k-l*l := by omega
  have r : (i-j)*(i+j)=(i-j)*(k+l) := by
    calc (i-j)*(i+j) = i*i-j*j := by grind
         _ = k*k-l*l := sq
         _ = (k-l)*(k+l) := by grind
         _ = (i-j)*(k+l) := by rw [path]
  have e := Int.eq_of_mul_eq_mul_left (show i-j≠0 by omega) r
  exact Or.inr ⟨by omega,by omega⟩

theorem coordinate (p : 0≤δ)
    (a : 0≤i ∧ i≤n) (b : 0≤j ∧ j≤n) (c : 0≤k ∧ k≤n) (f : 0≤l ∧ l≤n)
    (near : Close (base δ n) (addr δ n i-addr δ n j) (addr δ n k-addr δ n l)
      (20*(δ+1))) :
    (i=j ∧ k=l) ∨ (i=k ∧ j=l) := by
  obtain ⟨t,lo,hi⟩ := near
  have sa := addr_range p a.1 a.2
  have sb := addr_range p b.1 b.2
  have sc := addr_range p c.1 c.2
  have sf := addr_range p f.1 f.2
  have div : t=0 := by
    apply spaced (m:=base δ n) (r:=2*addr δ n n+20*(δ+1))
    · unfold base unit
      omega
    · unfold base unit
      omega
    · omega
    · omega
  rw [div,Int.zero_mul] at lo hi
  apply unique_diff a b c f
  have h : (code n i-code n j)-(code n k-code n l)=0 := by
    apply spaced (m:=unit δ) (r:=20*(δ+1)) (Int.le_of_lt (unit_pos p))
      (by unfold unit;omega)
    all_goals
      rw [Int.mul_comm (_-_) _,Int.mul_sub,Int.mul_sub,Int.mul_sub]
      unfold addr at lo hi
      omega
  omega

structure Book (A I : Type) where
  max : I → Int
  nonneg : ∀ i, 0≤max i
  place : A → I
  rank : A → Int
  pos : ∀ x, 0<rank x
  cap : ∀ x, rank x≤max (place x)
  distinct : ∀ x y, place x=place y → rank x=rank y → x=y

namespace Book
variable {A I : Type} (b : Book A I)
open Classical in
noncomputable def digit (i : I) (x : Option A) :=
  match x with
  | none => 0
  | some a => if b.place a=i then b.rank a else 0

noncomputable def shift (δ : Int) (x : Option A) (i : I) :=
  addr δ (b.max i) (b.digit i x)

theorem blank (δ : Int) (i : I) : b.shift δ none i=0 := by
  simp [shift,addr,code,digit]

theorem digit_range (i : I) (x : Option A) :
    0≤b.digit i x ∧ b.digit i x ≤ b.max i := by
  cases x with
  | none => exact ⟨by simp [digit],b.nonneg i⟩
  | some x =>
    by_cases eq : b.place x=i
    · subst i
      simpa [digit] using And.intro (Int.le_of_lt (b.pos x)) (b.cap x)
    · simp [digit,eq,b.nonneg]

theorem recover {y : Option A} {x : A}
    (same : b.digit (b.place x) (some x)=b.digit (b.place x) y) :
    some x=y := by
  have := b.pos x
  cases y with
  | none => simp [digit] at same; omega
  | some y =>
    by_cases eq : b.place y=b.place x
    · simp [digit,eq] at same
      exact congrArg some (b.distinct x y eq.symm same)
    · simp [digit,eq] at same
      omega

theorem separated (p : 0≤δ)
    {x u : A} {y v : Option A} (neq : some x≠y) (neq' : some u≠v)
    (near : ∀ i, Close (base δ (b.max i))
      (b.shift δ y i-b.shift δ (some x) i)
      (b.shift δ v i-b.shift δ (some u) i) (20*(δ+1))) :
    x=u ∧ y=v := by
  have localEq : ∀ i, (b.digit i y=b.digit i (some x) ∧
      b.digit i v=b.digit i (some u)) ∨
      (b.digit i y=b.digit i v ∧ b.digit i (some x)=b.digit i (some u)) :=
    fun i => coordinate p (b.digit_range i _) (b.digit_range i _)
      (b.digit_range i _) (b.digit_range i _) (near i)
  have hit : x=u := by
    rcases localEq (b.place x) with miss | yes
    · exact False.elim (neq (b.recover miss.1.symm))
    · exact Option.some.inj (b.recover yes.2)
  refine ⟨hit,?_⟩
  cases y with
  | some a =>
    rcases localEq (b.place a) with miss | yes
    · exact False.elim (neq (b.recover miss.1).symm)
    · exact b.recover yes.1
  | none =>
    cases v with
    | none => rfl
    | some a =>
      rcases localEq (b.place a) with miss | yes
      · exact False.elim (neq' (b.recover miss.2).symm)
      · exact (b.recover yes.1.symm).symm

def near (δ : Int) (e f : I → Int) := ∀ i, Close (base δ (b.max i)) (e i) (f i) δ

theorem nonzero (p : 0≤δ) (x : A) :
    ¬ (∀ i, Close (base δ (b.max i)) (b.shift δ (some x) i) 0 (20*(δ+1))) := by
  intro n
  let i := b.place x
  have k : Close (base δ (b.max i))
      (b.shift δ (some x) i-b.shift δ none i)
      (b.shift δ none i-b.shift δ none i) (20*(δ+1)) := by
    rw [b.blank,Int.sub_zero,Int.sub_zero]
    exact n i
  have h := coordinate p (b.digit_range i (some x)) (b.digit_range i none)
    (b.digit_range i none) (b.digit_range i none) k
  rcases h with h | h <;> exact Option.some_ne_none _ (b.recover h.1)

end Book
end GSH.Mix.External
