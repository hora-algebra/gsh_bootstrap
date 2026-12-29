module

public import GSH.Boundary.Meeting
public import GSH.Mixed.Geom.Rim

@[expose] public section

/-! The end of the projection depends on the first few letters
of a following maximal run. Its left endpoint need not be matched. -/
set_option autoImplicit false
namespace GSH.Boundary
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}

variable {U : Panel W w T t} {U' : Panel W w' T u}
    {aa bb nn n₁ i₁ : Nat}

variable {D₀ D₁ D₂ : Run A}

structure ArcEnd (R : Raw A g) (w w' : Word A) (b bb : Nat) (D₀ D₁ : Run A) : Prop where
  slide : Slide R w w' b bb
  before : D₀.lo≤b
  other : D₁.lo≤bb
  wide : b+4*g.d≤D₀.stop R
  stop : D₀.stop R+bb=D₁.stop R+b
  period : D₀.q=D₁.q

namespace ArcEnd
variable (h : ArcEnd R w w' b bb D₀ D₁)
include h

theorem symm : ArcEnd R w' w bb b D₁ D₀ :=
  ⟨h.slide.symm,h.other,h.before,by have := h.wide; have := h.stop;omega,
    h.stop.symm,h.period.symm⟩

theorem sees (hit : D₀.Sees R w D₂) :
    ∃ X, Twin b bb D₂ X ∧ D₁.Sees R w' X := by
  have := h.wide
  have := hit.2.1.offset
  have := hit.2.1.small
  have := hit.2.2
  have := g.positive
  obtain ⟨X,pair,yes,after⟩ := h.slide.moves hit.2.1 (by omega)
  have := pair.starts h.slide.cov hit.2.1
  have := h.stop
  exact ⟨X,pair,fun e => by subst X;have := h.other;omega,yes,by omega,by omega⟩

theorem target : D₀.target R w+bb=D₁.target R w'+b := by
  cases e : D₀.preview R w with
  | some H' =>
    have s₀ := Run.preview_some.mp e
    obtain ⟨X,pair,s₁⟩ := h.sees s₀
    rw [s₀.target_eq,s₁.target_eq,pair.starts h.slide.cov s₀.2.1]
  | none =>
    cases f : D₁.preview R w' with
    | some H' =>
      obtain ⟨_,_,hit⟩ := h.symm.sees (Run.preview_some.mp f)
      rw [Run.preview_some.mpr hit] at e
      contradiction
    | none => simpa [Run.target,e,f] using h.stop

theorem missing_le (left : D₀.Yes R w L) (room : 2*g.d≤L)
    (right : D₁.Yes R w' L) :
    D₀.count R-D₀.short R w≤D₁.count R-D₁.short R w' := by
  have e := D₀.pos_diff R (left.short_end room).1
  have s₀ := left.short_bounds room
  have s₁ := right.short_bounds room
  have f := D₁.pos_diff R (right.short_end room).1
  have q₀ := left.positive
  have a := h.stop
  have := h.target
  unfold Run.stop at a
  apply Nat.le_of_not_gt
  intro bad
  have m := Nat.mul_le_mul_right D₀.q (show (D₁.count R-D₁.short R w')+1 ≤
      D₀.count R-D₀.short R w by omega)
  rw [Nat.succ_mul] at m
  rw [←h.period] at f s₁
  omega

theorem missing (left : D₀.Yes R w L) (room : 2*g.d≤L)
    (right : D₁.Yes R w' L) :
    D₀.count R-D₀.short R w=D₁.count R-D₁.short R w' :=
  Nat.le_antisymm (h.missing_le left room right) (h.symm.missing_le right room left)

end ArcEnd

theorem edgeOf (h : Slide R w w' b bb)
    (left : Crossing P₀ U a b) (right : Crossing P₀ U' aa bb) :
    ArcEnd R w w' b bb U.run U'.run := by
  have := W.margins
  have := g.positive
  have q₀ := Nat.le_mul_of_pos_right (88*g.base) U.ok.run.positive
  have q₁ := Nat.le_mul_of_pos_right (88*g.base) U'.ok.run.positive
  have := left.central.reach
  have := right.central.reach
  have := left.crosses.before
  have := right.crosses.before
  have := left.crosses.length
  have := right.crosses.length
  have := U.ok.run.inner (by omega)
  have := U'.ok.run.inner (by omega)
  obtain ⟨G,pair,yes,start⟩ := h.rim U.ok.run (by omega) left.crosses.after
  have := pair.right
  have eq := yes.unique U'.ok.run (by omega)
  subst G
  have := U.ok.run.span
  have := U'.ok.run.span
  exact ⟨h,by omega,by omega,by omega,
    pair.stop h.cov U.ok.run (by omega) U'.ok.run (by omega),pair.period⟩

end
end GSH.Boundary
