module

public import GSH.Later.Input

@[expose] public section

/-! The common late calculation has identical current data and the
two next positions, including the first requested site, translate by
the same amount. This remains true when no live site is available. -/
set_option autoImplicit false
namespace GSH.Later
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
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}

namespace After
variable (h : After F t u j j')
include h

theorem whereAt (delay : 12*s.δ≤n) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) :
    F.whereAt S (desk F B table ν) t (j+n)+j'=F.whereAt S (desk F B table ν) u (j'+n)+j := by
  rw [Almanac.whereAt,Almanac.whereAt,h.data delay]
  have := F.space.facts;have := F.space.large
  split
  · exact h.scalar (by omega)
  next v _ => exact h.route (n:=n) (by omega) (Startup.route v)

theorem first (delay : 12*s.δ≤n) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) :
    F.firstAt S (desk F B table ν) t (j+n)+j'=F.firstAt S (desk F B table ν) u (j'+n)+j := by
  apply Rejoin.picked h.toSuffix
  · have := F.space.large
    have := F.threshold_forward S (desk F B table ν) t (j+n)
    omega
  rw [Almanac.requestAt,Almanac.requestAt,Almanac.clearance,Almanac.clearance,h.data delay]
  have := h.whereAt delay B table ν
  omega

theorem retains (delay : 12*s.δ≤n) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) :
    Retains F S (desk F B table ν) t u (j+n) (j'+n) j j' := by
  have a := h.steady delay B table ν
  have d := h.step (n:=n) (by have := F.space.large;omega)
  have b := h.first delay B table ν
  refine ⟨by rw [total,total,h.between_eq delay],by rw [a],by rw [a],d,b,?_⟩
  rw [Almanac.okHigh,Almanac.okHigh,h.ok delay]
  exact and_congr_right fun _ => by omega

end After
end
end GSH.Later
