module

public import GSH.Mixed.Geom.RoleWindow

@[expose] public section

/-! Slots in the physical future of a high visit when no pair
straddles this visit. -/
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

namespace RoleWindow
variable (h : RoleWindow L t u x y i i')
include h


theorem alone (old : a.Alone L t) (_late : i≤a.output)
    (new : a'.Known L u) (after : i'≤a'.output) (eq : a.output+y=a'.output+x)
    (clean : NoSplit L u i') : a'.Alone L u := by
  refine ⟨⟨new,?_⟩,?_⟩
  · rintro ⟨z',via⟩
    obtain ⟨z,b,mate,_,k,_⟩ := h.symm.mates (clean _ _ via after) via
    have e := mate.2.1.same old.1.1 h.pos (by have := k.output;omega)
    subst b
    exact old.1.2 ⟨z,mate⟩
  rintro ⟨z',via⟩
  obtain ⟨b,z,mate,k,_⟩ := h.symm.mates after via
  have e := mate.1.same old.1.1 h.pos (by have := k.moved.output;omega)
  subst b
  exact old.2 ⟨z,mate⟩

theorem own (old : a.Own c L t) (late : i≤a.output) (clean : NoSplit L u i') :
    ∃ a' c', a'.Own c' L u ∧ SeenAs L t u ((y:Int)-x) a a' ∧
      SeenAs L t u ((y:Int)-x) c c' ∧ i'≤a'.output := by
  rcases old with ⟨alone,rfl⟩|mate
  · obtain ⟨b,p,r⟩ := h.map alone.1.1 late
    exact ⟨b,b,.inl ⟨h.alone alone late p.seen' r (by have := p.moved.output;omega)
      clean,rfl⟩,p,p,r⟩
  obtain ⟨b,d,m,e,s₀,p⟩ := h.mates late mate
  have q := h.identify mate.2.1 (by have := mate.order h.pos;omega) m.2.1 s₀.output
  exact ⟨b,d,.inr m,e,q,p⟩

end RoleWindow
end
end GSH.Mixed.Cold

