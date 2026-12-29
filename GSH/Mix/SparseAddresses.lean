module

public import GSH.Mix.Holes
public import GSH.Mix.Patterns

@[expose] public section

/-!
A deterministic realization of §16.2. It permits references to any
other name, not just inner names. All masks can be enlarged to the
difference neighborhood. The simultaneous loss budget is 209.
-/

set_option autoImplicit false
set_option exponentiation.threshold 500
namespace GSH.Mix.SparseAddresses
open GSH.Mix.Selection GSH.Mix.Holes GSH.Mix.Guards GSH.Mix.Patterns

variable {A B : Type} {H : Nat} {d R : Int}
abbrev Slot (B : Type) := {p : SetOfTests B // allowed p}

theorem bit_cost (bits : Small (fun _ : B => True) H) :
    Small (fun _ : Slot B => True) ((2*H+1)^392) :=
  (test_count bits).inverse Subtype.val (fun s _ => s.property)
    (fun _ _ _ _ h => Subtype.ext h)

noncomputable def address (d R : Int) (code : Codes A B)
    (x : A) (a : Slot B) : Int :=
  match code.index x a.val with
  | none => 0
  | some i => leftShift d R i

noncomputable def extra (d R : Int) (code : Codes A B)
    (x : Option A) (a : Slot B) : Int :=
  match x with
  | none => 0
  | some y => address d R code y a

def conflict (d R : Int) (code : Codes A B) (Z : Slot B → Int) (x : A)
    (f : Option A) : Prop :=
   f ≠ some x ∧
   ∀ i, NearSet (order d) R (D d)
        (Z i - address d R code x i + extra d R code f i)

theorem sparseCore (pos : 0<R) (space : 100*R<d) (code : Codes A B)
    (Z : Slot B → Int) :
    Small (fun x => ∃ f, conflict d R code Z x f) 209 := by
  classical
  let P := fun x => ∃ f, conflict d R code Z x f
  by_cases small : Small P 209
  · exact small
  let f (x : A) : Option A := if h : P x then Classical.choose h else none
  have yes : ∀ x, P x → conflict d R code Z x (f x) := by
    intro x h
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have proper : ∀ x, P x → f x ≠ some x := fun x h => (yes x h).1
  obtain ⟨l,free⟩ := fourteen proper small
  let pool := l ++ l.filterMap f
  have inside : ∀ x, x ∈ l → x ∈ pool := fun x hx => List.mem_append.mpr (Or.inl hx)
  have len : pool.length≤28 := by
    have := free.size
    have := List.length_filterMap_le f l
    unfold pool
    rw [List.length_append]
    omega
  obtain ⟨ps,same,lens,absent,found⟩ := code.assign len l free.nodup inside
  let i : Slot B := ⟨ps,same.trans free.size,lens⟩
  obtain ⟨j,bound,no⟩ := avoid pos space (Z i)
  obtain ⟨x,hx,chosen⟩ := found j (by rw [free.size]; exact bound)
  have forced := (yes x (free.selected x hx)).2 i
  have addr : address d R code x i = leftShift d R j := by
    change code.index x i.val = some j at chosen
    unfold address
    rw [chosen]
  have blank : extra d R code (f x) i=0 := by
    cases eq : f x with
    | none => rfl
    | some y =>
      have fm : y ∈ l.filterMap f := List.mem_filterMap.mpr ⟨x,hx,eq⟩
      have notin : y ∉ l := fun hy => free.avoids _ _ hx hy eq
      have first : code.index y i.val = none := absent y (List.mem_append.mpr (Or.inr fm)) notin
      change address d R code y i=0
      unfold address
      rw [first]
  rw [addr,blank,Int.add_zero] at forced
  exact False.elim (no forced)

noncomputable def masks (d R : Int) (code : Codes A B) (inner : A → Prop) :
    GSH.Mix.Guards.Array A (Slot B) := ⟨order d,R,U d,V d,inner,address d R code⟩

theorem simultaneous (pos : 0<R) (space : 100*R<d)
    (code : Codes A B) (inner : A → Prop) :
    (masks d R code inner).sparse 209 := by
  intro Z
  apply (sparseCore pos space code Z).implies
  intro x hit
  rcases hit with raw | diff | ⟨y,_,neq,opposite⟩
  · refine ⟨none,by simp,?_⟩
    intro i
    obtain ⟨v,hv,moved⟩ := raw i
    unfold extra
    simp only [Int.add_zero]
    exact ⟨v,Holes.subset hv,moved⟩
  · refine ⟨none,by simp,?_⟩
    intro i
    unfold extra
    simp only [Int.add_zero]
    exact diff i
  · refine ⟨some y,fun e => neq (Option.some.inj e),?_⟩
    intro i
    obtain ⟨v,hv,moved⟩ := opposite i
    exact ⟨v,Holes.subset hv,moved⟩
end GSH.Mix.SparseAddresses


namespace GSH.Mix.SparseAddresses
open GSH.Mix.Patterns
variable {A : Type} {H : Nat} {d R : Int}

def binary (rank : A → Nat) (injective : ∀ x y, rank x=rank y → x=y)
    (span : ∀ x, rank x < 2^H) : Codes A (Fin H) where
  bit x i := (rank x).testBit i.val
  different := by
    intro x y ne
    by_cases diff : ∃ i : Fin H, (rank x).testBit i.val ≠ (rank y).testBit i.val
    · exact diff
    · apply False.elim
      apply ne
      apply injective
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases small : i<H
      · exact Classical.byContradiction (fun h => diff ⟨⟨i,small⟩,h⟩)
      · have low : 2^H ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (span x) low),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (span y) low)]

theorem realization (pos : 0<R) (space : 100*R<d)
    (rank : A → Nat) (injective : ∀ x y, rank x=rank y → x=y)
    (span : ∀ x, rank x < 2^H) (inner : A → Prop) :
    Small (fun _ : Slot (Fin H) => True) ((2*H+1)^392) ∧
      (masks d R (binary rank injective span) inner).sparse 209 := by
  have under : Small (fun x : Nat => x<H) H :=
    ⟨List.range H,by simp,fun _ h => List.mem_range.mpr h⟩
  have bound : Small (fun _ : Fin H => True) H :=
    under.inverse Fin.val (fun x _ => x.isLt) (fun _ _ _ _ h => Fin.ext h)
  exact ⟨bit_cost bound,simultaneous pos space _ inner⟩

end GSH.Mix.SparseAddresses

