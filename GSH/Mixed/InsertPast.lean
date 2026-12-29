module

public import GSH.Mixed.LaterVisits

@[expose] public section

/-!
The unconstrained reference can end on or off the old orbit.
When off, one more visit is counted at the new landing.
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

theorem arrival_label (live : q<P.bound) :
    P.arrival (P.pick 0) q=block P q+(if Attend P q then 0 else 1) := by
  split
  · next k =>
    obtain ⟨_,_,e⟩ := k
    rw [P.ordinary_arrival live e,Nat.add_zero]
    rfl
  next k =>
    have c : q<P.chart.step (P.pick 0) (P.earlier (P.pick 0) q) :=
      Nat.lt_of_le_of_ne (P.earlier_def _ _) (fun e => k ⟨live,_,e.symm⟩)
    rw [P.shortened_arrival live c]
    rfl

theorem KnownWindow.at_insert (length : 0<m)
    (e : Extended w v q) (live : Alive P q)
    (lag : block (route P w) r+m < block (route P w) q+
      (if Attend (route P w) q then 0 else 1))
    (clear : ∀ i, Paid w i → i≤r) :
    KnownWindow P (route P v) m q := by
  have grow := e.elapsed live
  have grow := grow.trans (arrival_label (P:=route P w) live.1)
  refine KnownWindow.last length (e.receipt live) (by omega) ?_
  intro k l h
  have u := clear k (((e.tags k).mp h).resolve_right (Nat.ne_of_lt l))
  rw [←e.old live.1 l]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right ((route P w).label_mono u) _) (grow.symm ▸ lag)

end
end GSH.Mixed.Cold

