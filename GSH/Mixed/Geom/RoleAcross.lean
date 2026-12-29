module

public import GSH.Mixed.Geom.RoleSeam

@[expose] public section

/-! Exact translation of all contacts strictly following a
central port. An incoming mate can be the central port itself. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}


open GSH.Bidding


namespace RoleMiddle
variable (h : RoleMiddle L t u x y i j a a')
include h

theorem incoming (large : 3*g.d<L) (old : z.Mate c L t) (after : a.output<c.output) :
    ∃ z' c' : PortRef α M V D b Aux g.d, z'.Mate c' L u ∧ c.Shift c' x y := by
  have late : a.output≤z.output := Nat.le_of_not_lt fun before =>
    Nat.not_le_of_lt after (old.first large h.old.known before)
  by_cases eq : z.output=a.output
  · have sg := old.1.same h.old.known h.tail.pos eq
    subst z;exact ⟨a',h.pair old⟩
  obtain ⟨z',prior,first⟩ := h.tail.future old.1 (by omega)
  obtain ⟨c',new,last⟩ := h.tail.future old.2.1 after
  exact ⟨z',c',first.mate last old prior new,last⟩

theorem alone (large : 3*g.d<L) (old : c.Alone L t) (after : a.output<c.output)
    (other : c'.Known L u) (eq : c.Shift c' x y) : c'.Alone L u := by
  have live : a'.output<c'.output := by have := h.shift.output;have := eq.output;omega
  refine ⟨⟨other,?_⟩,?_⟩
  · rintro ⟨z',m⟩
    obtain ⟨z,p,pair,move⟩ := h.symm.incoming large m live
    have same := pair.2.1.same old.1.1 h.tail.pos (by have := move.output;have := eq.output;omega)
    subst p
    exact old.1.2 ⟨z,pair⟩
  rintro ⟨z',m⟩
  obtain ⟨z,k,s₀⟩ := h.symm.tail.future m.2.1 (Nat.lt_trans live (m.order h.tail.pos))
  exact old.2 ⟨z,eq.symm.mate s₀ m old.1.1 k⟩

theorem own (large : 3*g.d<L) (old : c.Own z L t) (after : a.output<c.output) :
    ∃ c' z', c'.Own z' L u ∧ c.Shift c' x y ∧ z.Shift z' x y := by
  obtain ⟨c',k,s₀⟩ := h.tail.future old.start.1 after
  rcases old with ⟨alone,rfl⟩|pair
  · exact ⟨c',c',.inl ⟨h.alone large alone after k s₀,rfl⟩,s₀,s₀⟩
  obtain ⟨z',v,r₀⟩ := h.tail.future pair.2.1 (Nat.lt_trans after (pair.order h.tail.pos))
  exact ⟨c',z',.inr (s₀.mate r₀ pair k v),s₀,r₀⟩

end RoleMiddle
end
end GSH.Mixed.Cold

