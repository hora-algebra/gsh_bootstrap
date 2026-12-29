module

public import GSH.Mixed.Secured

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


variable {P' Q' : Line}

theorem Snip.exposed (e : Snip P Q i j)
    (past : P.Exposed P' q) (sites : Q.Exposed Q' q)
    (early : j≤q) : Snip P' Q' i j := by
  have x : P.earlier i j=P'.earlier i j := past.earlier (.inl rfl) (by omega)
  refine ⟨(attended_same sites (Nat.le_trans e.order early)).mp e.first,
    (attended_same sites early).mp e.last,e.order,?_,?_⟩
  · intro n lt
    rw [←x] at lt
    have l : P.chart.step i n≤q := Nat.le_trans (Nat.le_of_lt (P.lt_earlier.mp lt)) early
    have s : Q.chart.step i n≤q := by rw [e.inside n lt];exact l
    rw [←(sites.orbit (.inl rfl) n).eq s,←(past.orbit (.inl rfl) n).eq l,e.inside n lt]
  have l : Q.chart.step i (P.earlier i j)≤q := by rw [e.endAt];exact early
  rw [←x,←(sites.orbit (.inl rfl) _).eq l,e.endAt]

theorem Journey.exposed (e : Journey P Q m i j q)
    (past : P.Exposed P' q) (sites : Q.Exposed Q' q) :
    Journey P' Q' m i j q := by
  have alive {n} (u : n≤q) (h : Alive P n) : Alive P' n :=
    ⟨Nat.lt_of_le_of_lt u past.other,(past.same _ u).symm.trans h.2⟩
  have x : P.earlier i j=P'.earlier i j := past.earlier (.inl rfl) (by have := e.le;omega)
  refine ⟨⟨alive (Nat.le_trans e.left.order e.le) e.start,alive e.le e.pivot,
    alive (Nat.le_refl _) e.finish,e.lt,by rw [←x];exact e.enough,?_⟩,
    e.left.exposed past sites e.le,e.right.exposed past sites (Nat.le_refl _)⟩
  rw [←x,←(past.orbit (.inl rfl) _).eq (Nat.le_of_eq e.tail)]
  exact e.tail
end
end GSH.Mixed.Cold

