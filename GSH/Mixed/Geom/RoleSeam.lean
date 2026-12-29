module

public import GSH.Mixed.Geom.RoleCentral

@[expose] public section

/-! Physical high agreement admits two cases. A central port
can still be the rear half of an unlike pair. In either case
every subsequent raw port transports in full after the first. -/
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


structure FirstRole (L : Nat) (t : Incidence.Program α M V D b Aux d)
    (i : Nat) (a : PortRef α M V D b Aux d) : Prop where
  known : a.Known L t
  later : i<a.output
  first : ∀ c : PortRef α M V D b Aux d, c.Known L t → i≤c.output → a.output≤c.output

structure RoleMiddle (L : Nat) (t u : Incidence.Program α M V D b Aux d)
    (x y i j : Nat) (a a' : PortRef α M V D b Aux d) : Prop where
  old : FirstRole L t i a
  new : FirstRole L u j a'
  shift : MiddleShift a a' x y
  tail : RoleTail L t u x y a.output

def RoleSeam (L : Nat) (t u : Incidence.Program α M V D b Aux d)
    (x y i j : Nat) :=
  (RoleWindow L t u x y i j ∧ NoSplit L t i ∧ NoSplit L u j) ∨
    ∃ a a', RoleMiddle L t u x y i j a a'

namespace RoleMiddle
variable (h : RoleMiddle L t u x y i j a a')
include h

theorem symm : RoleMiddle L u t y x j i a' a :=
  ⟨h.new,h.old,h.shift.symm,h.tail.symm h.shift.output⟩

theorem starts (old : c.Known L t) (late : i≤c.output) :
    c=a ∨ ∃ c', c'.Known L u ∧ c.Shift c' x y ∧ a'.output<c'.output := by
  have := h.old.first _ old late
  by_cases eq : a.output=c.output
  · exact .inl (old.same h.old.known h.tail.pos eq.symm)
  exact .inr (h.tail.all old (by omega) h.shift.output)

theorem pair (old : a.Mate c L t) :
    ∃ c', a'.Mate c' L u ∧ c.Shift c' x y := by
  obtain ⟨c',new,d₀⟩ := h.tail.future old.2.1 (old.order h.tail.pos)
  exact ⟨c',h.shift.mate d₀ old h.new.known new,d₀⟩

end RoleMiddle
end
end GSH.Mixed.Cold

