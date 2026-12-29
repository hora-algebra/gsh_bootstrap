module

public import GSH.Incidence.Index

@[expose] public section

/-!
Reading an actual interval in the presence of arbitrary
zero-width symbols. The suffix of x after its last letter
is part of the observation when y contains a letter.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open Avoider Cold
open scoped Classical
noncomputable section
variable {A M V D : Type} {d i j k : Nat} {T : Action A M V}
    {x y z t : Tape A M D d} {a : Symbol A M D d}

def between (t : Tape A M D d) (i j : Nat) :=
  (t.take (index t j)).drop (index t i)

def lead (t : Tape A M D d) := t.take (index t (headAt t))
def remnant (t : Tape A M D d) := t.drop (index t (headAt t))

theorem index_first (h : i≤headAt x) :
    index (x++y) i=index x i := by
  induction x generalizing i with
  | nil =>
    have : i=0 := Nat.eq_zero_of_le_zero h
    rw [this,index_zero,index_zero]
  | cons a x ih =>
    rw [head_cons] at h
    by_cases p : i=0
    · simp [p]
    rw [List.cons_append,index_cons (by omega),index_cons (by omega),ih (by omega)]

theorem index_later (h : headAt x<i) :
    index (x++y) i=x.length+index y (i-headAt x) := by
  induction x generalizing i with
  | nil => simp [show headAt ([] : Tape A M D d)=0 from rfl]
  | cons a x ih =>
    rw [head_cons] at h
    rw [List.cons_append,index_cons (by omega),ih (by omega),List.length_cons,head_cons a x,
      show i-headAt [a]-headAt x=i-(headAt [a]+headAt x) by omega]
    omega

theorem between_equal (t : Tape A M D d) (i : Nat) : between t i i = [] := by
  simp [between]

theorem between_three (x y z : Tape A M D d) :
    between (x++y++z) (headAt x) (headAt (x++y)) =
    if headAt y=0 then [] else remnant x++lead y := by
  split
  · rename_i h
    rw [head_advance,h,Nat.add_zero,between_equal]
  rename_i nz
  have e : headAt x≤headAt (x++y) := by rw [head_advance];omega
  have g := Nat.le_refl (headAt (x++y))
  rw [between,index_first g,index_first e,index_first (Nat.le_refl _),
    List.take_append_of_le_length (index_le ..),index_later (by rw [head_advance];omega),
    head_advance,Nat.add_sub_cancel_left,List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (index_le ..)]
  rfl

theorem lead_cons_pos (p : 0<headAt (a::t)) : lead (a::t)=a::lead t := by
  rw [lead,index_cons p,List.take_succ_cons,head_cons,Nat.add_sub_cancel_left]
  rfl

theorem remnant_cons_pos (p : 0<headAt (a::t)) : remnant (a::t)=remnant t := by
  rw [remnant,index_cons p,List.drop_succ_cons,head_cons,Nat.add_sub_cancel_left]
  rfl

theorem lead_zero (h : headAt t=0) : lead t=[] := by simp [lead,h]

theorem remnant_zero (h : headAt t=0) : remnant t=t := by simp [remnant,h]

end
end GSH.Mixed.Geom.Tape
