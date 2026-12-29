module

public import GSH.Mixed.Pace
public import GSH.Mixed.Reverse

@[expose] public section

/-!
The readings at both ends of a slot. Both endpoints are marked
at their actual declarations. No declaration is guessed from
the nearby physical fields.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {s d L b : Nat}
  {D : GSH.Beacon.Ports U s}


namespace PortRef
variable {t : Incidence.Program α M V D b Aux d}
    {i j : Nat} {a c : PortRef α M V D b Aux d}

def Reaches (L : Nat) (t : Incidence.Program α M V D b Aux d) (j : Nat)
    (x : Pair α M V D b Aux d) := x.1.Own x.2 L t ∧ x.2.output=j

def recorded (L : Nat) (t : Incidence.Program α M V D b Aux d) (j : Nat) :=
  if h : ∃ x, Reaches L t j x then some (Prod.map norm norm h.choose) else none

theorem Own.recorded (h : a.Own c L t) (large : 3*d<L) :
    PortRef.recorded L t c.output=some (a.norm,c.norm) := by
  unfold PortRef.recorded
  split
  · next yes =>
    obtain ⟨m,e⟩ := yes.choose_spec
    have right := m.end_known.same h.end_known (by omega) e
    rw [right] at m
    rw [show yes.choose=(a,c) from Prod.ext (h.unique_left large m) right]
    rfl
  · next no => exact (no ⟨(a,c),h,rfl⟩).elim

theorem record_ok (h : recorded L t j=some (a,c)) :
    ∃ z w : PortRef α M V D b Aux d, z.Own w L t ∧ w.output=j ∧ z.norm=a ∧ w.norm=c := by
  unfold recorded at h
  split at h
  · next yes =>
    obtain ⟨k,u⟩ := yes.choose_spec
    have eq := Option.some.inj h
    exact ⟨_,_,k,u,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  contradiction

theorem adjacent (ha : Listed α) (hm : Listed M) (hd : Listed (Record D M V b Aux))
    (large : 3*d<L) : Marked (recorded (α:=α) (M:=M) (V:=V) (D:=D) (b:=b) (Aux:=Aux) (d:=d) L) := by
  have pos : 0<L := by omega
  have f := package (d:=d) ha hm hd large
  have k := owned (d:=d) ha hm hd pos
  apply Marked.reverse k f.left
  intro t j u _
  cases u with
  | mk a c =>
    constructor
    · intro h
      obtain ⟨z,w,q,rfl,rfl,rfl⟩ := record_ok h
      exact ⟨_,q.order,q.owned,q.folded large⟩
    · rintro ⟨i,_,h,e⟩
      obtain ⟨z,w,q,rfl,rfl⟩ := Owned.spots h
      rw [q.folded large] at e
      exact (q.recorded large).trans e

end PortRef
end
end GSH.Mixed.Cold
