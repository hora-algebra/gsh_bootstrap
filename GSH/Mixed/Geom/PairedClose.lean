module

public import GSH.Mixed.Geom.PairedPort
public import GSH.Mixed.Geom.RestartSuffix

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

theorem close (last : Boundary.AtLast F₀) (old : i≤j) (new : i'≤j')
    (joint : Late F₀ t₀ t₁ (j+k) (j'+k))
    (view : ∀ z, 0<z → z≤k → observed T R t₀ (j+z)=observed T R t₁ (j'+z)) :
    Boundary.Close F₀ t₀ t₁ j j' := by
  have seen (z : Nat) (hz : 0<z) :
      observed T R t₀ (j+z)=observed T R t₁ (j'+z) := by
    by_cases early : z≤k
    · exact view z hz early
    exact joint.past (by omega) (by omega)
  have offset : F₀.o t₁=F₀.o t₀+((j':Int)-j) := by
    rw [last,last]
    have := joint.size
    omega
  have left : j+k≤F₀.stop t₀ := joint.left
  have right : j'+k≤F₀.stop t₁ := joint.right
  have stop := joint.stop
  have full := joint.size
  have par : Parallel (F₀.actual t₀ pair.old) (F₀.actual t₁ pair.new) j j' :=
    ⟨show j≤F₀.stop t₀ by omega,show j'≤F₀.stop t₁ by omega,
      show F₀.stop t₀+j'=F₀.stop t₁+j by omega,
      show headAt t₀+j'=headAt t₁+j by omega,
      fun _ _ => seen _ (by have := F₀.space.facts;omega)⟩
  exact ⟨⟨pair.old,pair.new,offset,seen,⟨par,fun _ h _ => pair.answers F₀ old new h,
    fun _ h _ => pair.symm.answers F₀ new old h⟩⟩,pair.forward_port F₀ old new,
    pair.symm.forward_port F₀ new old⟩

end Paired
end
end GSH.Relocation

