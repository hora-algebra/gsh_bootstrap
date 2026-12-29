module

public import GSH.Delivery.Outlet

@[expose] public section

/-! The genuine positive receipt is attached to the donor tape,
with the same tag as its sender in the original projected word. -/
set_option autoImplicit false
namespace GSH.Delivery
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {role : Physical.Role K.n} {display : Int → Prop}
open PowerTrials
open Rightward HighPair
open GSH.Return GSH.Across
variable {window origin target costs : Nat} {assign : S.tag → Int → Int → Z}
   {slot : Fin l₀} {name : Dispatch.Call p M V} {seat : Seated W F B}
   {top₀ : Int} {w'' : Word A}

namespace Accepted
variable (h : Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂)
include h

theorem moves (val : Z) (written : ∀ t u v, assign t u v=val)
    (cfg : Scheme F B W slack)
    (seat : Seated W F B) (ex : Encounter F B table ν P₀ w' o' a b i j u)
    (west : Portage F P₀ w w' o' t u i a j) (flight : Geom.Flight P₀ w s origin a)
    (rel : Related F B t u i j)
    (win : Window F B t u j j) (limit : Limited T R B t j)
    (turn : Shifted P₀ w' a G₀) :
    ReceiptAs F B C₁ table ν P₀ w' o' a b i j u h₀ y val := by
  obtain ⟨_,ticket⟩ := h.move.supplied
  have stamp := h.receive seat win limit west.coord
  obtain ⟨c,U,yes⟩ := h.panel cfg.size ex west flight stamp turn
  obtain ⟨key,veto,_,bid⟩ := h.far
  rw [west.coord] at bid
  have far := rel.far bid
  have see := admitRight cfg.size.toFits ex.pure.active far yes.inlet.actual.cut
    (yes.spins cfg.size cfg.grid)
  exact ⟨⟨see,reads far,.inr (.inr ⟨ρ,f,r,a₂,v₂,stamp⟩)⟩,
    .inr ⟨ρ,r,G₀.q,f,c,β,e,α,basePoint R G₀ origin i,a₂,v₀,U,a₂,v₂,key,veto,
      yes,stamp,h.low,h.freedom,far,ticket.data.trans (written ..)⟩⟩

end Accepted
end
end GSH.Delivery
