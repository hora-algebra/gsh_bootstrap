module

public import GSH.Mixed.Geom.RoleShift
public import GSH.Mixed.Geom.SeenAs
public import GSH.Mixed.Geom.RoleHorizon

@[expose] public section

/-! Strict suffix comparison of two tapes. Offset is measured
at the physical contact, while the cutoff for included ports
may be the earlier high site. -/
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


def RoleMap (L : Nat) (t u : Incidence.Program α M V D b Aux d)
    (x y i i' : Nat) :=
  ∀ a : PortRef α M V D b Aux d, a.Known L t → i≤a.output →
    ∃ a', SeenAs L t u ((y:Int)-x) a a' ∧ i'≤a'.output

structure RoleWindow (L : Nat) (t u : Incidence.Program α M V D b Aux d)
    (x y i i' : Nat) : Prop where
  pos : 0<L
  forward : RoleMap L t u x y i i'
  backward : RoleMap L u t y x i' i

def NoSplit (L : Nat) (t : Incidence.Program α M V D b Aux d) (i : Nat) :=
  ∀ a c : PortRef α M V D b Aux d, a.Mate c L t → i≤c.output → i≤a.output

namespace RoleWindow
variable (h : RoleWindow L t u x y i i')
include h

theorem symm : RoleWindow L u t y x i' i := ⟨h.pos,h.backward,h.forward⟩

theorem map (old : a.Known L t) (late : i≤a.output) :
    ∃ a', SeenAs L t u ((y:Int)-x) a a' ∧ i'≤a'.output := h.forward a old late

theorem identify (old : a.Known L t) (late : i≤a.output)
    (new : a'.Known L u) (eq : a.output+y=a'.output+x) :
    SeenAs L t u ((y:Int)-x) a a' := by
  obtain ⟨b,k,_⟩ := h.map old late
  rw [←k.seen'.same new h.pos (by have := k.moved.output;omega)]
  exact k

theorem later (old : a.Known L t) (late : i≤a.output)
    (next : c.Known L t) (order : a.output<c.output) :
    ∃ c', c'.Known L u ∧ c.Shift c' x y ∧ i'≤c'.output := by
  obtain ⟨b,k,_⟩ := h.map old late
  obtain ⟨d,p,r⟩ := h.map next (by omega)
  obtain ⟨data,entry⟩ := k.after _ _ next p.seen' p.moved order
  exact ⟨d,p.seen',⟨data.symm,by omega,by have := p.moved.output;omega⟩,r⟩

theorem mates (late : i≤a.output) (f : a.Mate c L t) :
    ∃ a' c', a'.Mate c' L u ∧ SeenAs L t u ((y:Int)-x) a a' ∧
      c.Shift c' x y ∧ i'≤a'.output := by
  obtain ⟨b,k,lo⟩ := h.map f.1 late
  obtain ⟨d,p,r,_⟩ := h.later f.1 late f.2.1 (f.order h.pos)
  have v := h.identify f.2.1 (by have := f.order h.pos;omega) p r.output
  exact ⟨b,d,k.mate v h.pos f,k,r,lo⟩

end RoleWindow
end
end GSH.Mixed.Cold

