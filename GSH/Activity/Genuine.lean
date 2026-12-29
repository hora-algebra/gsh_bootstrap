module

public import GSH.Activity.Future

@[expose] public section

/-! On the actual opposite low incidences, each direct pilot
or predicted list gives its part of the qualification. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)
variable {F Z} {W : Lens} {m : PortRef A M V D b Aux g.d}
    {c₀ x : Nat} {t y q₀ v₀ : Int} {brief : Option Int}

namespace ExposedV

theorem start_pilot (e : ExposedV W m c₀ y q₀ v₀ brief)
    (l : Lit W F B Z) {o : D.W.Mark}
    (ok : permitted L w) (prev : F.Prev w m.output j)
    (addr : D.W.hitY (c₀-j:Int) o)
    (past : F.UsesWest h c₀ o.1 w m.output) : F.OpenOK h w m := by
  have eq : m.origin%D.W.order=(c₀:Int)%D.W.order := by
    rw [PortRef.origin,ite_eq_right (by rw [e.angle.1];decide),Record.atV,e.stored,e.actual]
    apply Eq.symm
    apply Mix.Residues.congr_add rfl
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (Int.dvd_trans l.left_order (e.known.period e.positive e.short l.wide)))
  apply (F.west_congr m.west m.saved.x.isSome eq).mpr
  rw [PortRef.west,ite_eq_right (by rw [e.angle.1];decide),e.stored]
  exact ⟨ok,rfl,o,⟨_,prev,addr⟩,past⟩

end ExposedV

theorem direct_start (ok : permitted L w) (has : m.kind.left)
    (past : F.UsesWest h m.left m.saved.left.pilot w m.output) : F.OpenOK h w m := by
  unfold OpenOK PortRef.origin PortRef.west
  rw [ite_eq_left has,ite_eq_left has]
  exact ⟨ok,past⟩

theorem direct_finish (Z : D.E.Coarse B.k) (ok : permitted L w) (has : m.kind.right)
    (future : F.UsesEast h m.right m.saved.right.pilot w m.output) :
    F.EndOK (B:=B) Z h w m := by
  have eq := m.right_bias
  rw [PortRef.dest,ite_eq_left has] at eq
  rw [eq] at future
  unfold EndOK PortRef.east
  rw [ite_eq_left has]
  exact ⟨ok,future⟩

end Almanac
end
end GSH.Mixed.Cold
