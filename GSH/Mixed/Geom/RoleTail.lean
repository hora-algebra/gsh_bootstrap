module

public import GSH.Mixed.Geom.RoleResidue
public import GSH.Mixed.Geom.RoleKnown

@[expose] public section

/-! Arbitrary histories and exactly the same suffix. No
requirement that an old hard output be the last hard output. -/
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


structure RoleTail (L : Nat) (t u : Incidence.Program α M V D b Aux d) (x y i : Nat) :
    Prop where
  pos : 0<L
  text : ∃ l r w, t=l++w ∧ u=r++w ∧ WellFormed L w ∧ headAt l=i ∧ headAt l+y=headAt r+x

namespace RoleTail
variable (h : RoleTail L t u x y i)
include h

theorem symm (eq : i+y=i'+x) : RoleTail L u t y x i' := by
  obtain ⟨p,l,r,w,a,b,c,f,g⟩ := h
  exact ⟨p,r,l,w,b,a,c,by omega,g.symm⟩

theorem future (old : a.Known L t) (le : i<a.output) :
    ∃ a', a'.Known L u ∧ a.Shift a' x y := by
  obtain ⟨p,l,r,w,rfl,rfl,wf,rfl,e⟩ := h
  obtain ⟨early,k⟩ := Spot.crop old wf le p
  exact ⟨⟨a.data,_,_⟩,k.put r,rfl,by simp only;omega,by simp only;omega⟩

theorem start (old : a.Known L t) (le : i<a.output) : i≤a.input := by
  obtain ⟨p,l,r,w,rfl,_,wf,rfl,_⟩ := h
  exact (Spot.crop old wf le p).1

theorem identifies (old : a.Known L t) (le : i<a.output)
    (new : a'.Known L u) (eq : a.output+y=a'.output+x) : a.Shift a' x y := by
  obtain ⟨_,k,d₀⟩ := h.future old le
  rw [←k.same new h.pos (by have := d₀.output;omega)]
  exact d₀

theorem all (old : a.Known L t) (le : i<a.output) (eq : i+y=i'+x) :
    ∃ a', a'.Known L u ∧ a.Shift a' x y ∧ i'<a'.output := by
  obtain ⟨z,k,d₀⟩ := h.future old le
  exact ⟨z,k,d₀,by have := d₀.output;omega⟩

end RoleTail
end
end GSH.Mixed.Cold

