module

public import GSH.Mixed.ReceiptRead

@[expose] public section

/-!
Absolute and relative positions. A canonical local prefix is
characterized by the literal gap it names. Only such gaps can
give a new announcement on a continuation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {x y z t : Tape α M D d}
  {w : Journal α M D d} {i j k : Nat}

def FirstGap (t : Tape α M D d) (i : Nat) := i≤t.length ∧ Canonical (t.take i)

namespace FirstGap

theorem eq (h : FirstGap t i) : index t (gap t i)=i := (gap.index_gap t h.1).mpr h.2
theorem valid (k : j≤headAt t) : FirstGap t (index t j) := ⟨index_le _ _,gap.taken k⟩

theorem after (h : FirstGap t j) (lt : i<j) : gap t i<gap t j := by
  apply Nat.lt_of_le_of_ne (gap.ordered t (Nat.le_of_lt lt))
  intro e
  have b := index_first (x:=t.take i) (y:=t.drop i) (Nat.le_refl _)
  rw [List.take_append_drop] at b
  change index t (gap t i)=_ at b
  rw [e,h.eq] at b
  have le := index_le (t.take i) (headAt (t.take i))
  rw [List.length_take] at le
  omega

theorem crossing (h : i≤x.length) (y z : Tape α M D d) : FirstGap (x++y) i ↔ FirstGap (x++z) i := by
  simp only [FirstGap,List.take_append_of_le_length h,List.length_append]
  have a : i≤x.length+y.length := by omega
  have b : i≤x.length+z.length := by omega
  simp only [a,b]

theorem split (x y : Tape α M D d) : FirstGap (x++y) x.length ↔ Canonical x := by
  simp [FirstGap]

end FirstGap

namespace Journal

def attach (w : Journal α M D d) (t : Tape α M D d) := w++plain t

def point (w : Journal α M D d) (t : Tape α M D d) (i : Nat) :=
  headAt w+gap t i

def localAt (w : Journal α M D d) (t : Tape α M D d) (i : Nat) :=
  index t (i-headAt w)

@[simp] theorem start (w : Journal α M D d) (t : Tape α M D d) :
    point w t 0=headAt w := by simp [point,gap];rfl

@[simp] theorem stop (w : Journal α M D d) (t : Tape α M D d) :
    point w t t.length=headAt w+headAt t := by simp [point,gap.at_last]

@[simp] theorem cut (w : Journal α M D d) (x y : Tape α M D d) :
    point w (x++y) x.length=headAt w+headAt x := by rw [point,gap.split]

@[simp] theorem length_at (w : Journal α M D d) (x : Tape α M D d) :
    headAt (attach w x)=headAt w+headAt x := by rw [attach,head_advance,plain_head]

theorem bounds (w : Journal α M D d) (x : Tape α M D d) (i : Nat) :
    headAt w≤point w x i ∧ point w x i≤headAt (attach w x) := by
  have := gap.valid x i
  rw [point,length_at];omega

theorem point_order (w : Journal α M D d) (t : Tape α M D d) (e : i≤j) :
    point w t i≤point w t j := Nat.add_le_add_left (gap.ordered t e) _

theorem point_strict (w : Journal α M D d) (k : FirstGap t j) (e : i<j) :
    point w t i<point w t j := Nat.add_lt_add_left (k.after e) _

theorem point_common (w : Journal α M D d) (h : i≤x.length) (y z : Tape α M D d) :
    point w (x++y) i=point w (x++z) i := by rw [point,point,gap.crossing h y z]

theorem local_point (w : Journal α M D d) (h : FirstGap t i) :
    localAt w t (point w t i)=i := by
  rw [localAt,point,Nat.add_sub_cancel_left,h.eq]

theorem receives (lo : headAt w≤i) (hi : i≤headAt (attach w t)) :
    FirstGap t (localAt w t i) ∧ point w t (localAt w t i)=i := by
  rw [length_at] at hi
  have b : i-headAt w≤headAt t := by omega
  exact ⟨FirstGap.valid b,by rw [localAt,point,gap.at_index b];omega⟩

theorem local_order (w : Journal α M D d) (t : Tape α M D d) (h : i≤j) :
    localAt w t i≤localAt w t j := index_mono t (Nat.sub_le_sub_right h _)

theorem local_strict (lo : headAt w≤i) (hi : j≤headAt (attach w t)) (h : i<j) :
    localAt w t i<localAt w t j := by
  rw [length_at] at hi
  exact index_strict (by omega) (by omega)

theorem local_lt (k : FirstGap t j) (h : i<point w t j) (lo : headAt w≤i) :
    localAt w t i < j := by
  have e := local_strict lo (bounds w t j).2 h
  rwa [local_point w k] at e

theorem local_common (w : Journal α M D d) (h : i≤headAt w+headAt x)
    (y z : Tape α M D d) : localAt w (x++y) i=localAt w (x++z) i := by
  have b : i-headAt w≤headAt x := by omega
  rw [localAt,localAt,index_first b,index_first b]

end Journal
end
end GSH.Mixed.Cold
