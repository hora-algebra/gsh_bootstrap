module

public import GSH.Mixed.Snip

@[expose] public section

/-!
The two structural ranks and the raw geometry determine the
entire window, including the incoming edge and the block labels.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


open Journal

structure Journey (P Q : Line) (m i j q : Nat) : Prop extends Hinge P m i j q where
  left : Snip P Q i j
  right : Snip P Q j q

namespace Journey
variable {Q' : Line} (h : Journey P Q m i j q)
include h

theorem track : Q.chart.step i m=q := by
  have eq := h.right.endAt
  rw [P.exact_visit h.tail] at eq
  have visit := congrArg (fun r => Q.chart.step r (m-P.earlier i j)) h.left.endAt
  rw [←Q.chart.step_add,Nat.add_sub_of_le h.enough,eq] at visit
  exact visit

theorem blocks : block Q q=block Q i+m :=
  let ⟨_,_,e⟩ := h.left.first
  Q.proceed e h.track h.right.last.1

theorem profile (other : Journey P Q' m i j q) (le : n≤m) :
    Q.chart.step i n=Q'.chart.step i n := by
  rcases Nat.lt_or_ge n (P.earlier i j) with u|l
  · rw [h.left.inside _ u,other.left.inside _ u]
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Q.chart.step_add,Q'.chart.step_add,h.left.endAt,other.left.endAt,
    h.right.through h.tail _ (by omega),other.right.through h.tail _ (by omega)]

theorem visit (other : Journey P Q' m i j q) (low : i≤r) (up : r≤q)
    (old : Attend Q r) : Attend Q' r := by
  obtain ⟨_,n,k⟩ := Orbit.suffix h.left.first old low
  have e : n≤m := Q.chart.time_iff.mp (by rw [k,h.track];exact up)
  exact Orbit.add other.left.first ⟨Nat.lt_of_le_of_lt up other.right.last.1,
    n,(h.profile other e).symm.trans k⟩

theorem compare (other : Journey P Q' m i j q) (low : i≤r) (up : r≤q) :
    block Q r + block Q' i = block Q' r + block Q i := by
  obtain ⟨l,k,e⟩ := h.left.first
  obtain ⟨a,b,g⟩ := other.left.first
  unfold block
  rw [Q.visit e l,Q'.visit g a]
  have k₀ : Q.chart.step (Q.pick 0) k≤min (r+1) Q.bound := by rw [e];omega
  have b₀ : Q'.chart.step (Q'.pick 0) b≤min (r+1) Q'.bound := by rw [g];omega
  have x : Q.label i r=Q'.label i r := by
    rcases Nat.eq_or_lt_of_le up with rfl|lt
    · rw [Q.visit h.track h.right.last.1,Q'.visit other.track other.right.last.1]
    have x : Q.label i r≤m := Q.label_le.mpr (by rw [h.track];omega)
    have y : Q'.label i r≤m := Q'.label_le.mpr (by rw [other.track];omega)
    apply Nat.le_antisymm
    · apply Q.label_le.mpr
      rw [h.profile other y]
      have := Q'.label_le.mp (Nat.le_refl (Q'.label i r))
      have := other.right.last.1
      omega
    apply Q'.label_le.mpr
    rw [←h.profile other x]
    have := Q.label_le.mp (Nat.le_refl (Q.label i r))
    have := h.right.last.1
    omega
  unfold Line.label at *
  rw [Q.earlier_suffix k₀,e,Q'.earlier_suffix b₀,g,x]
  omega

end Journey

end
end GSH.Mixed.Cold

