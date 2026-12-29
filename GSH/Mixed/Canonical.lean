module

public import GSH.Mixed.Change
public import GSH.Incidence.Between

@[expose] public section

/-!
Canonical cuts for a single retained-letter position. A fresh
query can be made only before the zero operations in its gap.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {x y z t : Tape α M D d} {i j k n : Nat}

def Canonical (x : Tape α M D d) := x=[] ∨ ∃ y a, x=y++[.letter a]

namespace Canonical

theorem regular : Observable (Canonical (α:=α) (M:=M) (D:=D) (d:=d)) := by
  apply (Observable.empty_word.two
    ((Observable.fixed True).plus (Observable.headed
      (fun a : Symbol α M D d => ∃ b, a=.letter b) Observable.empty_word)) Or).iff
  intro x
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,v,rfl,_,a,y,rfl,⟨b,rfl⟩,rfl⟩
    exact ⟨u,b,rfl⟩
  rintro ⟨y,a,rfl⟩
  exact ⟨_,_,rfl,trivial,_,[],rfl,⟨_,rfl⟩,rfl⟩

theorem counted : index x (headAt x)=x.length ↔ Canonical x := by
  constructor
  · intro h
    by_cases a : x=[]
    · exact .inl a
    obtain ⟨u,l,rfl⟩ := Journal.finish_end a
    have step : 0<headAt [l] := by
      apply Nat.lt_of_not_ge
      intro e
      rw [head_advance,Nat.eq_zero_of_le_zero e,Nat.add_zero,index_first (Nat.le_refl _)] at h
      rw [List.length_append,List.length_singleton] at h
      have := index_le u (headAt u)
      omega
    cases l <;> first | exact Or.inr ⟨_,_,rfl⟩ | exact False.elim (Nat.lt_irrefl _ step)
  · rintro (rfl|⟨u,a,rfl⟩)
    · rfl
    rw [head_advance,show headAt ([Symbol.letter a] : Tape α M D d)=1 from rfl,
      index_later (by omega),Nat.add_sub_cancel_left,List.length_append]
    rfl

theorem index_eq (h : Canonical x) (y : Tape α M D d) :
    index (x++y) (headAt x)=x.length := by
  rw [index_first (Nat.le_refl _),counted.mpr h]

theorem add {x y : Tape α M D d} (h : Canonical x) : Canonical (x++y) ↔ Canonical y := by
  rw [←counted,←counted]
  by_cases k : headAt y=0
  · rw [head_advance,k,Nat.add_zero,h.index_eq,index_zero,List.length_append]
    omega
  rw [index_later (by rw [head_advance];omega),head_advance,Nat.add_sub_cancel_left,List.length_append]
  omega

end Canonical

def gap (t : Tape α M D d) (i : Nat) := headAt (t.take i)

namespace gap

theorem split (x y : Tape α M D d) : gap (x++y) x.length=headAt x := by
  simp [gap]

theorem before (x y : Tape α M D d) (h : i≤x.length) :
    gap (x++y) i=gap x i := by
  unfold gap
  rw [List.take_append_of_le_length h]

theorem after (x y : Tape α M D d) (i : Nat) :
    gap (x++y) (x.length+i)=headAt x+gap y i := by
  rw [gap,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,head_advance]
  rfl

theorem valid (x : Tape α M D d) (i : Nat) : gap x i≤headAt x := by
  have e := head_advance (x.take i) (x.drop i)
  rw [List.take_append_drop] at e
  exact Nat.le_of_add_right_le (Nat.le_of_eq e.symm)

theorem ordered (t : Tape α M D d) (h : i≤j) : gap t i≤gap t j := by
  unfold gap
  have w := valid (t.take j) i
  simpa only [gap,List.take_take,Nat.min_eq_left h] using w

theorem index_gap (t : Tape α M D d) (h : i≤t.length) :
    index t (gap t i)=i ↔ Canonical (t.take i) := by
  have e := index_first (y:=t.drop i) (x:=t.take i) (Nat.le_refl _)
  rw [List.take_append_drop] at e
  rw [gap,e,←Canonical.counted,List.length_take,Nat.min_eq_left h]

theorem at_index (h : i≤headAt t) : gap t (index t i)=i := head_index_of_le h

theorem at_last : gap t t.length=headAt t := by simp [gap]

theorem taken (h : i≤headAt t) : Canonical (t.take (index t i)) :=
  (index_gap _ (index_le _ _)).mp (by rw [at_index h])

theorem label {P : Line} {i j : Nat} (t : Tape α M D d) (lt : i≤j) :
    block P (gap t i) ≤ block P (gap t j) := P.label_mono (ordered t lt)

theorem crossing (h : i≤x.length) (y z : Tape α M D d) : gap (x++y) i=gap (x++z) i := by
  rw [before _ _ h,before _ _ h]

end gap
end
end GSH.Mixed.Cold
