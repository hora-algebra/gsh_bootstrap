module

public import GSH.Mixed.Geom.ZoneMarks

@[expose] public section

/-! Geometric preconditions for the two-sided angular offer.
The service zone and all observation widths are those of the
actual site and the circuit, in original letters. -/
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

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}


namespace Seated
variable (seat : Seated W F B) (size : B.Local)
include seat size

theorem room (lane : InLane (F.actual t proof) W w o window origin i) :
    S.Room γ (line R.letter (letters t)) i π.d s.δ := by
  have l := seat.lamp
  have bound : γ.Q≤g.d := by
    rw [←l,←seat.pins.period]
    exact Int.ofNat_le.mpr W.small.2
  refine ⟨?_,B.high,?_,?_⟩
  · intro j _
    have h : 10000*P.pad<(S.F.lev (j+1)).d := S.B.period_bound j
    have := γ.look
    have := γ.bp
    have := size.prep
    have := P.pp
    omega
  · have := F.space.large
    have := F.space.facts
    have := seat.fits.scale
    omega
  intro x z
  have := B.high
  have := seat.fits.scale
  have := g.big
  have := g.thick
  exact lane.defined bound z.1 (by have := z.2;omega)

theorem actualStart (west : S.F.L tag (x-i))
    (kind : (S.F.info tag).1=.ordinary family)
    (t : Tape A M Y g.d) :
    i≤x ∧ x+P.pad≤i+(probe F B t i:Int) ∧
      x+Circuit.threshold S≤i+(probe F B t i:Int) := by
  have b := Circuit.ordinaryStart west kind (show x=i+(x-i:Int) by omega)
  have := size.far
  have := S.width_bounds
  have : P.pad<S.F.a := S.B.lower_bound
  have := seat.fits.positionAt (t:=t) (i:=i)
  unfold Circuit.threshold Station.width at *
  omega

theorem pause (lane : InLane (F.actual t proof) W w o window origin i)
    (high : F.highOK S t i)
    (west : S.F.L tag (x-i)) (kind : (S.F.info tag).1=.ordinary family)
    (bad : ¬B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) x) :
    ∃ y ρ f r G, Landing F B W w t origin i y ρ f r G ∧
      B.Interruption (line R.letter (letters t)) (plainAt T R t)
        i family ρ f y r (basePoint R G origin i) (G.count R) := by
  obtain ⟨lo,first,second⟩ := seat.actualStart size west kind t
  obtain ⟨y,ρ,f,r,_,G,rec₀⟩ := seat.recover lane high lo first second bad
  exact ⟨y,ρ,f,r,G,rec₀.landing size west kind,rec₀.pause seat size lane west kind⟩

end Seated
end
end GSH.Startup
