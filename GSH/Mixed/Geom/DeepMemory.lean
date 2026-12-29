module

public import GSH.Mixed.Geom.DeepPort

@[expose] public section

/-! For a genuine positive arm the original and actual
receiver use the very same aligned support and phase, through
its maximal end. This is stronger than equality of stems. -/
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

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}


variable {w' : Word A} {o' : Run A → Prior → Record D M V b Aux}
    {u' : Program A M V D b Aux g.d} {θ : Nat}
    {anchors : Dispatch.Lists p} {turn : Bool} {target costs : Nat}
    {Q : Fin l₀ → Int → Prop} {rawTail : Word A}


namespace Landing
variable (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (winner : Bidding.WinningFlight F₀ P₀ w o₀ t₀ p₀ i window origin target costs
      turn J₀ anchors D₀ Q j₀ slot a)
    (part : Trial.East R winner.raw rawTail)
    (mem : Bidding.Remembered F₀ t₀ u' i (W.coord w a) θ)
include land winner part mem

theorem again :
    Landing F₀ B W (winner.raw.apply rawTail) u' origin i y ρ f r G := by
  have ahead : a+g.G≤winner.raw.front := winner.arms.ahead
  have early := winner.assessed.far
  have start := winner.flight.margin
  exact land.recalled winner.lane (a:=a)
    (part.before.smaller (Nat.le_refl _) ahead) (by omega) mem.past (by omega)

omit part in
theorem declared : Rejoin.bit S R t₀ i r q f=Rejoin.bit S R u' i r q f :=
  land.permit winner.lane mem.past (by have := winner.assessed.far;omega)

end Landing

namespace Landing
variable (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (seat : Seated W F₀ B)
    (winner : Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ i window origin target costs
      turn J₀ anchors D₀ Q j₀ slot a)
    (part : Trial.East R winner.raw rawTail)
    (hit : B.Lifted C₁ (line R.letter (letters t₀)) (plainAt T R t₀)
      ρ f i z₀ r (basePoint R G origin i) (G.count R) name display assign slot (W.coord w a))
include land seat winner part hit

theorem positive :
    Shifted seat.pins (winner.raw.apply rawTail) a G ∧
      G.lo+2*W.pre+2*g.d≤a ∧ a+2*g.d≤G.hi := by
  obtain ⟨phase,span,live⟩ := land.shifted seat winner.lane winner.flight hit
  have ahead : a+g.G≤winner.raw.front := winner.arms.ahead
  have early := (land.bounds winner.lane).2.2.2.2
  have := winner.flight.margin
  exact ⟨⟨part.before.yes phase.support (.inl rfl) (by omega),
    phase.past,phase.live,phase.early,phase.legal⟩,span,live⟩

end Landing
end
end GSH.Startup

