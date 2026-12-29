module

public import GSH.Mixed.Arc

@[expose] public section

/-!
Ordered symbol index of a retained letter gap. A payment,
if made, occurs before all zero-width operations at that gap.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open Avoider Cold
open scoped Classical
noncomputable section
variable {A M V D : Type} {d i j k : Nat} {T : Action A M V}
    {x y z t : Tape A M D d} {a : Symbol A M D d}

def index : Tape A M D d → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 0
  | a::t, i+1 => index t (i+1-headAt [a])+1

@[simp] theorem index_zero (t : Tape A M D d) : index t 0=0 := by
  cases t <;> rfl

theorem index_cons (pos : 0<i) : index (a::t) i=index t (i-headAt [a])+1 := by
  cases i <;> first | contradiction | rfl

theorem head_cons (a : Symbol A M D d) (t : Tape A M D d) :
    headAt (a::t)=headAt [a]+headAt t := head_advance [a] t

theorem head_le_one (a : Symbol A M D d) : headAt [a] ≤ 1 :=
  List.length_filterMap_le _ [a]

theorem index_le (t : Tape A M D d) (i : Nat) : index t i≤t.length := by
  induction t generalizing i with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.succ_le_succ (ih _)

theorem index_past (e : headAt t<i) : index t i=t.length := by
  induction t generalizing i with
  | nil => rfl
  | cons a t ih =>
    rw [head_cons] at e
    rw [index_cons (by omega),ih (by omega),List.length_cons]

theorem head_index (t : Tape A M D d) (i : Nat) :
    headAt (t.take (index t i))=min i (headAt t) := by
  induction t generalizing i with
  | nil => simp [headAt,letters]
  | cons a t ih =>
    by_cases h : i=0
    · subst i
      simp [headAt,letters]
    rw [index_cons (by omega),List.take_succ_cons,head_cons,head_cons a t,ih]
    have := head_le_one a
    omega

theorem head_index_of_le (h : i≤headAt t) :
    headAt (t.take (index t i))=i := by rw [head_index,Nat.min_eq_left h]

theorem index_mono (t : Tape A M D d) (h : i≤j) : index t i≤index t j := by
  induction t generalizing i j with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [index_cons (by omega),index_cons (by omega)]
      exact Nat.succ_le_succ (ih (by omega))

theorem index_strict (h : i<j) (k : j≤headAt t) : index t i<index t j := by
  have a := index_mono t (Nat.le_of_lt h)
  have b := head_index_of_le (Nat.le_trans (Nat.le_of_lt h) k)
  by_cases e : index t i=index t j
  · rw [e,head_index_of_le k] at b
    omega
  omega

end
end GSH.Mixed.Geom.Tape
