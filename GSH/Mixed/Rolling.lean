module

public import GSH.Mixed.Journey

@[expose] public section

/-!
The synthetic window still has room for the next general receipt
after arbitrarily many default visits or on-orbit payments.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}



namespace Snip
theorem idle (a : Attend Q i) (P : Line) : Snip P Q i i :=
  ⟨a,a,Nat.le_refl _,fun k before => False.elim (by
    have z := P.lt_earlier.mp before
    have e : i≤P.chart.step i k := P.chart.order_time (Nat.zero_le _) _
    omega),
    by rw [show P.earlier i i=0 from P.exact_visit (f:=i) (i:=0) rfl];rfl⟩

variable (a : Snip P Q i j)
include a

theorem following (eq : P.chart.step i n=j) (same : Q.next j=P.next j)
    (live : P.next j<Q.bound) :
    Snip P Q i (P.next j) := by
  have next : P.chart.step i (n+1)=P.next j := by rw [Chart.step_succ,eq];rfl
  refine ⟨a.first,Orbit.add a.last (.one live same),Nat.le_trans a.order (Nat.le_of_lt (P.next_adv _)),
    ?_,?_⟩
  · rw [P.exact_visit next]
    exact fun k h => a.through eq k (Nat.le_of_lt_succ h)
  rw [P.exact_visit next,Chart.step_succ,a.through eq n (Nat.le_refl _),eq]
  exact same

theorem rolled (low : P.next i<j) : Snip P Q (P.next i) j := by
  have k : 1<P.earlier i j := P.lt_earlier.mpr low
  have eq : Q.chart.step i 1=P.next i := a.inside 1 k
  have change : P.earlier i j=1+P.earlier (P.next i) j :=
    P.earlier_forward (Nat.lt_trans (P.next_adv _) low)
  refine ⟨Orbit.add a.first ⟨Nat.lt_trans low a.last.1,1,eq⟩,a.last,Nat.le_of_lt low,?_,?_⟩
  · intro k before
    have z := a.inside (1+k) (by omega)
    rw [Q.chart.step_add,eq,P.chart.step_add] at z
    exact z
  have stop := a.endAt
  rw [change,Q.chart.step_add,eq] at stop
  exact stop

end Snip

def KnownWindow (P Q : Line) (m q : Nat) := ∃ i j, Journey P Q m i j q

theorem Journey.ordinary (left : Snip P Q i q) (start : Alive P i) (stop : Alive P q)
    (low : i<q) (steps : P.chart.step i m=q) : Journey P Q m i q q :=
  ⟨⟨start,stop,stop,low,Nat.le_of_eq (P.exact_visit steps),
    by rw [P.exact_visit steps,Nat.sub_self];rfl⟩,left,.idle left.last _⟩

theorem KnownWindow.move (a : KnownWindow P Q m q)
    (same : Q.next q=P.next q) (live : Alive P (P.next q)) (ok : P.next q<Q.bound) :
    KnownWindow P Q m (P.next q) := by
  obtain ⟨i,j,h⟩ := a
  have end₁ := h.right.following h.tail same ok
  have tail : P.chart.step j (m-P.earlier i j+1)=P.next q := by
    rw [Chart.step_succ,h.tail];rfl
  by_cases e : P.next i<j
  · have d := P.earlier_forward h.lt
    have r := h.enough
    have first : Alive P (P.next i) :=
      ⟨Nat.lt_trans e h.pivot.1,P.next_site (Nat.lt_trans e h.pivot.1)⟩
    refine ⟨_,_,⟨first,h.pivot,live,e,by omega,?_⟩,h.left.rolled e,end₁⟩
    exact (show m-P.earlier i j+1=m-P.earlier (P.next i) j by omega) ▸ tail
  have one : P.earlier i j≤1 := P.earlier_le.mpr (Nat.le_of_not_gt e)
  have := h.pos
  have := h.length
  exact ⟨_,_,Journey.ordinary end₁ h.pivot live (Nat.lt_of_le_of_lt h.le (P.next_adv _))
    ((show m-P.earlier i j+1=m by omega) ▸ tail)⟩

end
end GSH.Mixed.Cold

