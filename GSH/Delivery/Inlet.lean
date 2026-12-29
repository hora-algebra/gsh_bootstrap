module

public import GSH.Delivery.Docket

@[expose] public section

/-! Transport of the source conditions at a displaced seam.
The unmarked left word suffices for the earlier onset test. -/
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

theorem far_left (size : Stage F B W) :
    (i:Int)+Periods.cutoff S≤W.coord w a := by
  have := h.move.far
  have := size.scale;have := size.interval;have := size.reach
  have := B.wide;have := Periods.limits S
  omega

theorem starts : basePoint R G₀ origin i≤(i:Int)+2*π.d := by
  have := h.harbor.position
  have := h.harbor.onset
  have := h.land.fit.fits.gate
  have := h.land.fit.fits.scale
  have := ρ.size
  omega

theorem introAt (size : Stage F B W) (west : Portage F P₀ w w' o' t u i a j)
    (pure : Plain F S u i j) :
    Departing.Shift F B C₁ u i j ρ G₀.q f h₀ β e α (basePoint R G₀ origin i) a₂ v₀ := by
  obtain ⟨key,veto,_,bid⟩ := h.far
  have inlet := h.move.source
  have enough := h.far_left size
  have permit := h.permit
  have eq := west.coord
  rw [show (i:Int)+(W.coord w a-i:Int)=j by omega] at inlet
  rw [eq] at permit
  refine ⟨pure.active,visible bid,inlet,h.harbor.close,h.starts,h.land.pitch.symm,
    ((shared west pure).permit (by omega)).mp permit,?_⟩
  have := F.inside pure.active.1 pure.active.2.2.2.1
  have := pure.stop
  omega

theorem aligned (flight : Geom.Flight P₀ w s origin a) (eq : W.coord w a=j) :
    basePoint R G₀ origin i+a=(j:Int)+G₀.start R := by
  have := h.lane.position flight
  unfold basePoint
  omega

theorem sends (west : Portage F P₀ w w' o' t u i a j) :
    ∃ key, West (S.X.atKey key) S.B h₀ β (j-i:Int) (S.F.lev K.n).L
      (High.cut (fromGap R.letter u i) 0 (j-i:Int)) := by
  obtain ⟨key,veto,_,bid⟩ := h.far
  refine ⟨key,?_⟩
  rw [←common_slice west,←west.coord];exact bid.west

theorem equips (val : Z) (written : ∀ t u v, assign t u v=val)
    (size : Stage F B W) (west : Portage F P₀ w w' o' t u i a j)
    (flight : Geom.Flight P₀ w s origin a)
    (pure : Plain F S u i j)
    (stem : ∃ G', Stem G₀ G' ∧ Shifted P₀ w' a G' ∧
      (G'.lo:Int)+j≤i+(a:Int)+Periods.cutoff S) :
    SentAs F B C₁ P₀ w' a i j u h₀ val := by
  obtain ⟨G',prior,good,atStart⟩ := stem
  obtain ⟨key,sent⟩ := h.sends west
  have eq := h.aligned flight west.coord
  rw [←prior.starts R] at eq
  obtain ⟨_,ticket⟩ := h.move.supplied
  exact .inr ⟨ρ,G₀.q,f,β,e,α,basePoint R G₀ origin i,a₂,v₀,G',key,h.introAt size west pure,
    west.raw.clean,good,eq,atStart,sent,ticket.data.trans (written ..)⟩

end Accepted
end
end GSH.Delivery
