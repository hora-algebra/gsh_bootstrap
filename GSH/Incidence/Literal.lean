module

public import GSH.Incidence.Product

@[expose] public section

/-!
Endpoint and concatenation laws for the full step product
and for its underlying letter product.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open Avoider Cold
open scoped Classical
noncomputable section
variable {A M V D : Type} {d i j k : Nat} {T : Action A M V}
    {x y z t : Tape A M D d} {a : Symbol A M D d}

theorem take_between (t : Tape A M D d) (h : i≤j) :
    t.take (index t i)++between t i j=t.take (index t j) := by
  have a := List.take_append_drop (index t i) (t.take (index t j))
  rwa [List.take_take,Nat.min_eq_left (index_mono t h)] at a

theorem between_append (t : Tape A M D d) (h : i≤j) (v : j≤k) :
    between t i j++between t j k=between t i k := by
  apply List.append_cancel_left (as:=t.take (index t i))
  rw [←List.append_assoc,take_between t h,take_between t v,take_between t (Nat.le_trans h v)]

theorem between_prod (laws : Laws T) (t : Tape A M D d) (h : i≤j) (v : j≤k) :
    prod T (between t i k)=T.mul (prod T (between t i j)) (prod T (between t j k)) := by
  rw [←between_append t h v,prod_append laws]

theorem letters_index (h : i≤headAt t) :
    letters (t.take (index t i))=(letters t).take i := by
  have e := congrArg letters (List.take_append_drop (index t i) t)
  rw [letters_append] at e
  conv => rhs; rw [←e]
  have u : (letters (t.take (index t i))).length=i := head_index_of_le h
  rw [List.take_append_of_le_length (Nat.le_of_eq u.symm),List.take_of_length_le (Nat.le_of_eq u)]

theorem letters_between (h : i≤j) (v : j≤headAt t) :
    letters (between t i j)=((letters t).take j).drop i := by
  have e := congrArg letters (take_between t h)
  rw [letters_append,letters_index (Nat.le_trans h v),letters_index v] at e
  have f := List.take_append_drop i ((letters t).take j)
  rw [List.take_take,Nat.min_eq_left h] at f
  exact List.append_cancel_left (e.trans f.symm)

open High

def fromGap (a : A) (t : Tape A M D d) (i : Nat) :=
  High.shift (High.line a (letters t)) i

theorem cut_between (a : A) (h : i≤j) (v : j≤headAt t) :
    cut (fromGap a t i) 0 (j-i:Int)=letters (between t i j) := by
  rw [fromGap,cut_shift,Int.add_zero,show (i:Int)+(j-i)=j by omega,cut_line a _ h v,
    letters_between h v,List.drop_take]
  rfl

end
end GSH.Mixed.Geom.Tape
