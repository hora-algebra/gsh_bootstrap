module

public import GSH.Mixed.PortRef

@[expose] public section

/-!
The actual low slots. All nonempty outputs stay in the raw
list. The owned slots are obtained by replacing each unlike pair
by one interval from its first output to its second output.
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
  {a c z w : PortRef α M V D b Aux d}

section
variable (a c : PortRef α M V D b Aux d) (L : Nat)
    (t : Incidence.Program α M V D b Aux d)

def Open := a.Known L t ∧ ¬∃z : PortRef α M V D b Aux d, z.Mate a L t
def Alone := a.Open L t ∧ ¬∃z, a.Mate z L t
def Own := (a.Alone L t ∧ a=c) ∨ a.Mate c L t

def item : D.Item :=
  if a.output=c.output then a.saved.localItem a.kind a.left a.right
  else a.saved.pair c.saved a.left c.right

end

theorem Open.holds (h : a.Open L t) : ∃c, a.Own c L t := by
  by_cases k : ∃c, a.Mate c L t
  · obtain ⟨c,c0⟩ := k
    exact ⟨c,Or.inr c0⟩
  exact ⟨a,Or.inl ⟨⟨h,k⟩,rfl⟩⟩

namespace Own
variable (h : a.Own c L t)
include h

theorem start : a.Open L t := by
  rcases h with ⟨k,_⟩|m
  · exact k.1
  exact ⟨m.1,fun ⟨_,e⟩ => e.separate m⟩

theorem end_known : c.Known L t := by
  rcases h with ⟨k,rfl⟩|m
  · exact k.1.1
  exact m.2.1

theorem order : a.output≤c.output := by
  rcases h with ⟨_,rfl⟩|m
  · exact Nat.le_refl _
  have := m.positions
  have := m.2.1.long
  omega

theorem unique (large : 3*d<L) (k : a.Own z L t) : c=z := by
  rcases h with ⟨x,rfl⟩|m <;> rcases k with ⟨y,rfl⟩|n
  · rfl
  · exact (x.2 ⟨_,n⟩).elim
  · exact (y.2 ⟨_,m⟩).elim
  exact m.unique_right large n

theorem apart (large : 3*d<L) (k : z.Open L t) (earlier : a.output<z.output) :
    c.output<z.output := by
  rcases h with ⟨_,rfl⟩|m
  · exact earlier
  have le := m.first large k.1 earlier
  apply Nat.lt_of_le_of_ne le
  intro eq
  have e := m.2.1.same k.1 (by omega) eq
  exact k.2 ⟨a,e ▸ m⟩

theorem unique_left (large : 3*d<L) (k : z.Own c L t) : z=a := by
  rcases Nat.lt_trichotomy a.output z.output with lt|eq|lt
  · have := h.apart large k.start lt
    have := k.order
    omega
  · exact k.start.1.same h.start.1 (by omega) eq.symm
  have := k.apart large h.start lt
  have := h.order
  omega

theorem partners (pos : 0<L) :
    (a.item c).goal.back=c.saved.back c.kind c.right ∧
      (a.item c).goal.ahead=a.saved.ahead a.kind a.left := by
  unfold item
  rcases h with ⟨x,rfl⟩|m
  · rw [ite_eq_left rfl]
    exact a.saved.partners x.1.1.long.2.2 _ _
  rw [ite_eq_right (Nat.ne_of_lt (m.order pos))]
  exact a.saved.unlike c.saved m.roles.1 m.roles.2.2.2 _ _

end Own

theorem covered (k : a.Known L t) :
    (∃c, a.Own c L t) ∨ (∃z : PortRef α M V D b Aux d, z.Own a L t ∧ z.Mate a L t) := by
  by_cases x : ∃z : PortRef α M V D b Aux d, z.Mate a L t
  · obtain ⟨z,z0⟩ := x
    exact Or.inr ⟨z,Or.inr z0,z0⟩
  exact Or.inl (Open.holds ⟨k,x⟩)

end PortRef
end
end GSH.Mixed.Cold
