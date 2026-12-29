module

public import GSH.Mixed.Geom.ChapterFrame

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture


variable {P₃ Q Z X P₄ Q' Z' : Program A M V D b Aux g.d}


theorem placed {x y x' y' : Int}
    (old : EqAt a₀ ((j':Int)-j) x y)
    (one : x'=x+((m:Int)-n)) (two : y'=y+((m':Int)-n'))
    (l : j+m=j₁+n) (r : j'+m'=j₂+n') :
    EqAt a₀ ((j₂:Int)-j₁) x' y' := by
  have e := Mix.Residues.congr_add (u:=(m:Int)-n) old rfl
  unfold EqAt
  rwa [one,show y'-(j₂-j₁: Int)=y-(j'-j: Int)+(m-n: Int) by omega]

theorem shifted (old : MiddleShift a₁ a₂ j j') (one : a₁.Shift c₁ n m)
    (two : a₂.Shift c₂ n' m') (l : j+m=j₁+n) (r : j'+m'=j₂+n') :
    MiddleShift c₁ c₂ j₁ j₂ := by
  refine ⟨one.kind.symm.trans (old.kind.trans two.kind),?_,
    placed old.left one.left two.left l r,?_,?_⟩
  · unfold PortRef.CoreEq
    rw [←one.saved,←two.saved]
    exact old.data
  · have := old.output;have := one.output;have := two.output;omega
  rw [←one.data,←two.data]
  exact old.trim

namespace Paired
variable (pair : Paired L t₀ t₁ i i' j j')
include pair


theorem activePart (turn : OpenTo L t₀ i a₁.output) (moved : MiddleShift a₁ a₂ j j') :
    OpenTo L t₁ i' a₂.output := by
  intro c known after middle
  obtain ⟨d,yes,past,eq,_⟩ := pair.backward _ known after
  have := eq.output;have := moved.output
  have x := turn yes (by omega) (by omega)
  rwa [eq.kind]

end Paired
end
end GSH.Relocation


