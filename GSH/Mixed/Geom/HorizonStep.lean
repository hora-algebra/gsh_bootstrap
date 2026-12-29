module

public import GSH.Mixed.Geom.HorizonClock

@[expose] public section

/-! Payment from two visits before a high seam. The ordinal carried
by the registers counts to the seam, then both orbits have a common
displacement. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Recall
open scoped Classical
noncomputable section
variable {P Q : Line} {i j q q' k k' r r' m n δ a a' x x' : Nat}


structure SharedVisits (P Q : Line) (q q' k k' : Nat) : Prop where
  left : Attend P k
  right : Attend Q k'
  now : Attend P q
  there : Attend Q q'
  before : k≤q
  prior : k'≤q'
  equal : block P q+block Q k'=block Q q'+block P k
  paths : Routes P Q (P.next q) (Q.next q')

namespace SharedVisits
variable (h : SharedVisits P Q q q' k k')
include h

theorem time :
    ∃ d, P.chart.step k d=q ∧ Q.chart.step k' d=q' := by
  obtain ⟨_,d,here⟩ := Orbit.suffix h.left h.now h.before
  obtain ⟨_,d',there⟩ := Orbit.suffix h.right h.there h.prior
  have a : block P q=block P k+d := P.proceed h.left.2.choose_spec here h.now.1
  have b : block Q q'=block Q k'+d' := Q.proceed h.right.2.choose_spec there h.there.1
  have := h.equal
  exact ⟨d,here,by rwa [show d=d' by omega]⟩

theorem future (late : q<P.chart.step k n) :
    P.next q≤P.chart.step k n ∧ Q.next q'≤Q.chart.step k' n ∧
    P.chart.step k n+Q.next q'=Q.chart.step k' n+P.next q := by
  obtain ⟨d,here,there⟩ := h.time
  have ge : d+1≤n := by
    apply Nat.lt_of_not_ge
    intro no
    have := P.chart.order_time no k
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ge
  have left : P.chart.step k (d+1)=P.next q := by rw [Chart.step_succ,here];rfl
  have right : Q.chart.step k' (d+1)=Q.next q' := by rw [Chart.step_succ,there];rfl
  rw [P.chart.step_add k (d+1),Q.chart.step_add k' (d+1),left,right]
  exact ⟨P.chart.order_time (Nat.zero_le _) _,Q.chart.order_time (Nat.zero_le _) _,
    h.paths.step _⟩

theorem limit (late : q<x) (live : x≤P.bound)
    (eq : x+Q.next q'=x'+P.next q)
    (fee : P.Fewer k n x) : Q.Fewer k' n x' := by
  have old := (P.fewer_iff live).mp fee
  have := (h.future (Nat.lt_of_lt_of_le late old)).2.2
  have := h.paths.stops
  exact (Q.fewer_iff (by omega)).mpr (by omega)

theorem close {a : Aim} (fee : a.Closes P k) : a.Closes Q k' := by
  refine ⟨fee.1,fun _ n cap => h.limit h.now.1 (Nat.le_refl _) h.paths.stops ?_⟩
  exact fee.2 h.left.alive n cap

end SharedVisits
end
end GSH.Mixed.Cold

