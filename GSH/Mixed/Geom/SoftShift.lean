module

public import GSH.Mixed.Geom.WirePayment

@[expose] public section

/-! Physical hard events preceding the billed position of an episode
are impossible past that episode's retained base. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q q' h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}




theorem finish_not_hard {a : Geom.Kind} {j : Fin (3*g.d+1)} {z : Record D M V b Aux}
    {r₀ : Incidence.Program α M V D b Aux g.d} {o : Int}
    (yes : Finished v o a j z r₀)
    (early : o<width (cutSeal v).1) : a.hard=false := by
  obtain ⟨p,rfl,eq⟩ := yes
  let b₀ := p++[Symbol.output j a z]
  have fact : b₀++r₀=p++Symbol.output j a z::r₀ := by simp [b₀]
  have less : headAt b₀<headAt (cutSeal (b₀++r₀)).1 := by
    have he : width b₀=width p := by simp [b₀]
    rw [fact]
    unfold headAt width at *
    omega
  have := blank_before less
  simp [b₀,Symbol.isSeal] at this
  cases h : a.hard with
  | false => rfl
  | true => simp [h] at this

theorem soft_prefix (early : q≤headAt l+headAt (cutSeal v).1) :
    SoftZone L (l++v) (headAt l) q := by
  intro a yes lo hi
  obtain ⟨_,f⟩ := GSH.Fixture.Cove.completed yes
  rcases f.split with ⟨_,f',_⟩|f'
  · have := f'.bounds
    unfold headAt width at *
    omega
  apply finish_not_hard f'
  unfold headAt width at *
  omega

theorem Revises.soft (h : Revises L t u i i') (within : q'≤headAt u)
    (align : q+i'=q'+i) :
    SoftZone L t i q := by
  obtain ⟨l,r,v,rfl,rfl,_,_,_,low,eq⟩ := h
  rw [head_advance] at within
  intro a yes lo hi
  exact soft_prefix (by omega) yes (by omega) hi

end
end GSH.Joining

