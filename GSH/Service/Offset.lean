module

public import GSH.Service.Tile
public import GSH.Mixed.PortSlot

@[expose] public section

/-!
Finite observations at a signed offset from an arbitrary gap.
Both a position before zero and one past the last gap fail.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)

namespace Marked
variable {d : Nat} {X : Type} {v : Tape A M Y d → Nat → X}

def relative (v : Tape A M Y d → Nat → X) (k : Int) (t : Tape A M Y d) (i : Nat) :=
  if 0≤(i:Int)+k ∧ (i:Int)+k≤headAt t then some (v t (i+k:Int).toNat) else none

theorem relative_marked (a : Marked v) (k : Int) : Marked (relative v k) := by
  by_cases e : 0≤k
  · apply dynamic (Arc.delta k.toNat) a.right
    intro t i y _
    rw [relative]
    constructor
    · split
      next h => exact fun r => ⟨_,by omega,by omega,by omega,Option.some.inj r⟩
      simp
    · rintro ⟨j,_,r,q,h⟩
      dsimp only at q h
      rw [ite_eq_left (by omega),show (i+k:Int).toNat=j by omega,h]
  · apply retro (Arc.delta (-k).toNat) a.left
    intro t i y l
    rw [relative]
    constructor
    · split
      next h => exact fun r => ⟨_,by omega,by omega,Option.some.inj r⟩
      simp
    · rintro ⟨j,_,q,h⟩
      dsimp only at q h
      rw [ite_eq_left (by omega),show (i+k:Int).toNat=j by omega,h]

end Marked
end
end GSH.Mixed.Cold
