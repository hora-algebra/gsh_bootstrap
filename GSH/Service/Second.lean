module

public import GSH.Service.OldSite

@[expose] public section

/-! A signed displacement of the later argument of an interval
test, with the queried gap required to be inside the tape. -/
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

namespace Arc
variable {d : Nat} {w : Tape A M Y d → Nat → Nat → Prop}

theorem endOffset (h : Arc w) (z : Int) :
    Arc (fun t i j => ∃ c : Nat, (c:Int)=j+z ∧ i≤c ∧ c≤headAt t ∧ w t i c) := by
  by_cases p : 0≤z
  · apply (h.further (Arc.delta z.toNat)).iff
    intro t i j _ _
    constructor
    · rintro ⟨c,_,r,a,e⟩; exact ⟨c,by omega,by omega,r,a⟩
    · rintro ⟨c,e,_,r,a⟩; exact ⟨c,by omega,r,a,by omega⟩
  · apply (h.between (Arc.delta (-z).toNat)).iff
    intro t i j _ _
    constructor
    · rintro ⟨c,l,_,a,e⟩; exact ⟨c,by omega,l,by omega,a⟩
    · rintro ⟨c,e,l,_,a⟩; exact ⟨c,l,by omega,a,by omega⟩

theorem signed (z : Int) :
    Arc (fun (_ : Tape A M Y d) i j => (i:Int)=j+z) := by
  apply ((Arc.delta (-z).toNat).map (fun a => a ∧ z≤0)).iff
  intro t i j _ _
  omega

end Arc
end
end GSH.Mixed.Cold
