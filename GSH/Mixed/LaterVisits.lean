module

public import GSH.Mixed.SimpleHistory

@[expose] public section

/-!
Advancing a known operative history through unmodified visits
cannot require a second exceptional edge.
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
namespace KnownWindow

theorem steps (h : KnownWindow P (route P w) m r)
    (free : ∀ j, r<j → ¬Paid w j) (late : (route P w).chart.step r n<P.bound) :
    KnownWindow P (route P w) m ((route P w).chart.step r n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have lt := (route P w).chart.strict_time (Nat.lt_succ_self n) r
    have early : (route P w).chart.step r n<P.bound := Nat.lt_trans lt late
    have live : r<(route P w).chart.step r (n+1) :=
      (route P w).chart.strict_time (Nat.zero_lt_succ _) _
    rw [Chart.step_succ] at late live ⊢
    change (route P w).next _ < _ at late
    have same := route_same early (free _ live)
    change KnownWindow P (route P w) m ((route P w).next _)
    rw [same] at late ⊢
    exact (ih early).move same ⟨late,P.next_site late⟩ late

theorem following (h : KnownWindow P (route P w) m r)
    (free : ∀ j, r<j → ¬Paid w j)
    (later : Attend (route P w) q) (le : r≤q) :
    KnownWindow P (route P w) m q := by
  have past : Attend (route P w) r := by obtain ⟨_,_,l⟩ := h;exact l.right.last
  obtain ⟨live,n,e⟩ := Orbit.suffix past later le
  exact e ▸ h.steps free (n:=n) (e ▸ live)

end KnownWindow
end
end GSH.Mixed.Cold

