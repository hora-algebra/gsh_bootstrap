module

public import GSH.Mixed.Hinge
public import GSH.Mixed.Calendar

@[expose] public section

/-!
An ordinary chart followed as far as possible before a marked end.
The end itself is reached in the tagged chart. No short final edge
is counted twice.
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

structure Snip (P Q : Line) (i j : Nat) : Prop where
  first : Attend Q i
  last : Attend Q j
  order : i≤j
  inside : ∀ n, n<P.earlier i j → Q.chart.step i n=P.chart.step i n
  endAt : Q.chart.step i (P.earlier i j)=j

namespace Snip
variable (h : Snip P Q i j)
include h

theorem blocks : block Q j=block Q i+P.earlier i j :=
  let ⟨_,_,e⟩ := h.first
  Q.proceed e h.endAt h.last.1

theorem through (e : P.chart.step i n=j) :
    ∀ k, k≤n → Q.chart.step i k=P.chart.step i k := by
  intro k l
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · rw [e,←P.exact_visit e,h.endAt]
  exact h.inside _ ((P.exact_visit e).symm ▸ lt)

end Snip

theorem snip (start : Attend (route P w) i)
    (stop : Attend (route P w) j) (order : i≤j)
    (free : ∀ r, i<r → r<j → ¬Paid w r) :
    Snip P (route P w) i j := by
  let Q := route P w
  obtain ⟨live,n,e⟩ := Orbit.suffix start stop order
  have same : ∀ k, k<n → Q.chart.step i k=P.chart.step i k := by
    intro k l
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt : Q.chart.step i (k+1) < j :=
        Nat.lt_of_lt_of_eq (Q.chart.strict_time l _) e
      have l₀ : Q.chart.step i k < Q.chart.step i (k+1) :=
        Q.chart.strict_time (Nat.lt_succ_self _) _
      have back : i<Q.chart.step i (k+1) := Q.chart.strict_time (Nat.zero_lt_succ _) _
      have no := free _ back lt
      have right : Q.chart.step i k<P.bound := Nat.lt_trans l₀ (Nat.lt_trans lt live)
      rw [Chart.step_succ,Chart.step_succ,←ih (by omega)]
      exact route_same right no
  have s : P.earlier i j=n := by
    apply Nat.le_antisymm
    · apply P.earlier_le.mpr
      cases n with
      | zero => exact Nat.le_of_eq e.symm
      | succ n =>
        have l : Q.chart.step i n<P.bound := by
          have k : Q.chart.step i n<j :=
            Nat.lt_of_lt_of_eq (Q.chart.strict_time (Nat.lt_succ_self n) _) e
          exact Nat.lt_trans k live
        rw [Chart.step_succ,←same n (Nat.lt_succ_self _)]
        exact Nat.le_trans (Nat.le_of_eq e.symm) (route_earlier l)
    apply Nat.le_of_not_gt
    intro bad
    have t := P.earlier_def i j
    rw [←same _ bad] at t
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_eq (Q.chart.strict_time bad _) e) t
  exact ⟨start,stop,order,by rw [s];exact same,by rw [s];exact e⟩

end
end GSH.Mixed.Cold

