module

public import GSH.Mixed.Geom.CarryLanding

@[expose] public section

/-! Transfer of an actual positive receipt, including the
onset inequality for an arbitrary other east and the exact
natural support for the intended east. -/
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
    (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (flight : Flight seat.pins w s origin a)
    (hit : B.Lifted C₁ (line R.letter (letters t₀)) (plainAt T R t₀)
      ρ f i z₀ r (basePoint R G origin i) (G.count R) name display assign slot (W.coord w a))
include land seat lane flight hit

theorem shifted :
    Shifted seat.pins w a G ∧ G.lo+2*W.pre+2*g.d≤a ∧ a+2*g.d≤G.hi := by
  obtain ⟨_,_,_,_,κ,_,_,_,_,_,_,_,_,allowed,move,_⟩ := hit
  obtain ⟨first,last,small,large⟩ := land.lifted_count seat move
  have loc : (W.coord w a:Int)+origin=i+(a:Int) := by
    have := lane.position flight
    omega
  have fixed : localCut origin i (W.coord w a)=a := by unfold localCut;omega
  rw [fixed] at small large
  have hi := land.trace.front loc last
  have lit := land.trace.run
  have legal : seat.pins.Legal G a := by
    apply land.trace.legal loc κ
    rw [seat.lamp,Int.toNat_of_nonneg (Int.le_of_lt ρ.pos)]
    exact allowed
  obtain ⟨low,under⟩ := lit.advanced small large
  have := g.positive
  have := W.margins
  have := lit.offset
  have := lit.small
  exact ⟨⟨Run.support_size lit.support (by omega),by omega,by omega,under,legal⟩,by omega,hi⟩

theorem spliced (west : Portage F₀ seat.pins w w' o' t₀ u' i a j) :
    ∃ G', Stem G G' ∧ Shifted seat.pins w' a G' ∧
      (G'.lo:Int)+j≤i+(a:Int)+Periods.cutoff S := by
  obtain ⟨phase,span,_⟩ := land.shifted seat lane flight hit
  obtain ⟨G',stem,yes⟩ := west.prefixRaw.shifted phase span
  exact ⟨G',stem,yes,by rw [stem.start];exact land.onset lane flight west⟩

end Landing
end
end GSH.Startup

