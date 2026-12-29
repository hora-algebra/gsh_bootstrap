module

public import GSH.Mixed.TaggedJourney

@[expose] public section

/-!
A late endpoint after any clean advance admits a window, including
an endpoint reached by insertion of a shortening tag.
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

theorem KnownWindow.last (length : 0<m)
    (stop : Attend (route P w) q)
    (room : m<block (route P w) q)
    (past : ∀ r, r<q → Paid w r → block (route P w) r+m < block (route P w) q) :
    KnownWindow P (route P w) m q := by
  let Q := route P w
  obtain ⟨live,l,eq⟩ := stop
  have b : block Q q=l+1 := Q.visit eq live
  have e : m≤l := by change m<block Q q at room; omega
  let first := Q.chart.step (Q.pick 0) (l-m)
  have lt : first<q := Nat.lt_of_lt_of_eq (Q.chart.strict_time (by omega : l-m<l) _) eq
  have early : Attend Q first := ⟨Nat.lt_trans lt live,_,rfl⟩
  have arrival : Q.chart.step first m=q := by
    rw [show first=Q.chart.step (Q.pick 0) (l-m) from rfl,←Q.chart.step_add,
      Nat.sub_add_cancel e]
    exact eq
  have free : ∀ r, first<r → r<q → ¬Paid w r := by
    intro r low high tag
    have l₀ : block Q first= l-m+1 :=
      Q.visit (f:=Q.pick 0) (i:=l-m) rfl early.1
    have g : block Q first≤block Q r := Q.label_mono (Nat.le_of_lt low)
    have u : block Q r + m < block Q q := past _ high tag
    omega
  have sl : Attend Q q := ⟨live,l,eq⟩
  have seg := snip early sl (Nat.le_of_lt lt) free
  have e : P.earlier first q=m := (Q.exact_visit seg.endAt).symm.trans (Q.exact_visit arrival)
  refine ⟨first,q,⟨early.alive,sl.alive,sl.alive,lt,Nat.le_of_eq e,?_⟩,seg,.idle sl _⟩
  rw [e,Nat.sub_self]; rfl
end
end GSH.Mixed.Cold

