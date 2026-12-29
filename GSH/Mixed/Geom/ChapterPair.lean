module

public import GSH.Mixed.Geom.ChapterShift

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

namespace Paired
variable (pair : Paired L t₀ t₁ i i' j j')
include pair


variable (left : Chapter L t₀ u₀ n m i) (right : Chapter L t₁ u₁ n' m' i')
    (early : n<i) (early' : n'<i') (next : i+m=q+n) (next' : i'+m'=q'+n')
    (adjust : j+m=j₁+n) (adjust' : j'+m'=j₂+n')
include left right early early' next next' adjust adjust'


theorem remaining : EndMap L u₀ u₁ q q' j₁ j₂ := by
  intro a known late
  obtain ⟨a₀,yes,s,lo,openTo⟩ := left.original pair.pos early next known late
  obtain ⟨a',cert,after,eq,z,e,e'⟩ := pair.forward a₀ yes lo
  obtain ⟨c,named,p,h⟩ := left.episode pair.pos early yes lo openTo e
  obtain ⟨d,stored,p',h'⟩ := right.episode pair.pos early' cert (Nat.le_of_lt after)
    (pair.activePart openTo eq) e'
  have id := known.same named pair.pos (by have := p.output;have := s.output;omega)
  subst c
  refine ⟨d,stored,by have := p'.output;omega,shifted eq p p' adjust adjust',_,h,?_⟩
  rw [eq.kind]
  exact h'

theorem chapters (old : WellFormed L u₀) (new : WellFormed L u₁) :
    Paired L u₀ u₁ q q' j₁ j₂ :=
  ⟨pair.pos,old,new,pair.remaining left right early early' next next' adjust adjust',
    pair.symm.remaining right left early' early next' next adjust' adjust⟩

end Paired
end
end GSH.Relocation


