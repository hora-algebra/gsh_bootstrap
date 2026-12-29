module

public import GSH.Mixed.Geom.Replacement
public import GSH.Shelter.Offer

@[expose] public section

/-! A positive or standby family is associated to the actual
maximal raw support. Recording that support prevents any
ambiguity from alternative interval witnesses of the same
right phase. -/
set_option autoImplicit false
namespace GSH.Startup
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
open GSH.Survey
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}


def basePoint (R : Raw A g) (G : Run A) (origin i : Nat) := (G.start R:Int)+i-origin

structure Landing (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (W : Control R) (w : Word A) (t : Tape A M Y g.d)
    (origin i : Nat) (y : Int) (ρ : CountClock.Pitch π) (f : High.Line A)
    (r : Nat) (G : Run A) : Prop where
  fit : ContactFit W F B
  early : i≤y
  near : y≤i+Circuit.gate S
  spell : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) y (100*B.Ys) ρ f r
  trace : LaneTrace R w origin i (y-i).toNat r ρ.q.toNat f G

theorem Fits.gate (h : Fits F B) : 0<Circuit.gate S ∧ Circuit.gate S≤g.d ∧ g.d≤s.R := by
  have := S.width_bounds
  have := h.width
  have := F.space.facts
  unfold Circuit.gate
  omega

theorem ContactFit.land (fit : ContactFit W F B)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (lo : i≤y) (hi : y≤i+Circuit.gate S)
    (spell : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      y (100*B.Ys) ρ f r) :
    ∃ G, Landing F B W w t origin i y ρ f r G := by
  have := ρ.size
  have := ρ.pos
  have := fit.fits.scale
  have := B.wide
  have := fit.fits.gate
  have point : y=((i+(y-i).toNat:Nat):Int) := by omega
  have atCut := spell
  rw [point] at atCut
  have trueBreak : Periods.Broken T R t (i+(y-i).toNat) r ρ.q.toNat f :=
    reading atCut (by omega) (by omega) (by omega)
  obtain ⟨G,trace₀⟩ := lane.trace trueBreak (by omega)
  exact ⟨G,fit,lo,hi,spell,trace₀⟩

namespace Landing
variable (h : Landing F B W w t origin i y ρ f r G)
include h

theorem pitch : (G.q:Int)=ρ.q := by
  rw [h.trace.period,Int.toNat_of_nonneg (Int.le_of_lt ρ.pos)]

theorem start : (G.lo:Int)+i≤origin+y := by
  have := h.trace.near
  have := h.early
  omega

theorem wide : G.lo+1+2*g.d≤G.hi := by
  have := h.trace.last
  have := h.start
  have := h.spell.long
  have := B.wide
  have := h.fit.fits.scale
  have := g.positive
  omega

theorem enough : G.Yes R w 1 := Run.support_size h.trace.run.support h.wide

theorem bounds (lane : InLane (F.actual t proof) W w o window origin i) :
    origin+2*g.d<G.lo+2*s.δ ∧ G.lo≤origin+g.d ∧ R.top (G.count R)<1000 ∧
    G.count R<1002*g.base ∧ G.hi<origin+g.G := by
  have := B.size
  have := h.spell.long
  have := h.early
  have := h.near
  have := h.start
  have := h.fit.fits.gate
  have e := lane.support h.trace (by omega) (by omega)
  have := h.trace.last
  obtain ⟨v,key,l,r⟩ := lane.raw_key
  have := lane.size_bound
  have := F.space.room
  have := F.space.align
  have first : v<G.lo := Nat.lt_of_not_ge (fun k =>
    h.trace.run.no_key F.space.align k (by omega) key)
  exact ⟨by omega,by omega,e.2.2⟩

end Landing
end
end GSH.Startup
