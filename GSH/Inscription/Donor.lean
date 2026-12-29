module

public import GSH.Inscription.Armed

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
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

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


variable {X : Type} {μ : Inscription.Labels C₀ X} {ξ : X} {h₀ : S.tag}
    {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}
    {seat : Seated W F₀ B} {a' b' i' j' : Nat}
open Assimilation

open Rightward HighPair GSH.Sites
variable {w' w'' rawTail rawPad : Word A} {o' o'' : Run A → Prior → Record D M V b Aux}
   {u' u'' : Program A M V D b Aux g.d} {θ : Nat} {raw : Trial.Cut A}
   {l r' : Nat} {p' : WellFormed L u'}


namespace Stamped
variable (h : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin i a name assign h₀)
include h

theorem donor (val : Z) (written : ∀ t u v, assign t u v=val)
    (cfg : Scheme F₀ B W slack) (seat : Seated W F₀ B)
    (winner : Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ i window origin target costs
      turn J₀ anchors D₀ Q j₀ slot a)
    (part : Trial.East R winner.raw rawTail)
    (sp : Bidding.Spliced F₀ seat.pins w (winner.raw.apply rawTail) o' t₀ u' i a a (Dispatch.bit s turn))
    (mem : Bidding.Remembered F₀ t₀ u' i (W.coord w a) (Dispatch.bit s turn))
    (script : Startup.Script B u' table₀ W o' (winner.raw.apply rawTail))
    (room : viewedSpace s g C (extent g B)) :
    Encounter F₀ B table₀ ν seat.pins (winner.raw.apply rawTail) o' a a i (W.coord w a) u' ∧
    ∃ y, ReceiptAs F₀ B C₁ table₀ ν seat.pins (winner.raw.apply rawTail) o'
      a a i (W.coord w a) u' h₀ y val := by
  have ready := winner.assessed
  have high := (Assimilation.approach ready.valid ready.high ready.site seat.fits.width).active
  have lit := ready.high.high.light ready.high.before winner.arms.in_place.2.1 ready.high.text
  have rel := GSH.Return.related cfg.size (mem.common high) ready.high.endAt lit rfl mem.past room
  have off : 5*S.F.N≤W.coord w a := by
    have := seat.fits.width
    have := winner.lane.bounds
    have := g.big
    have := g.thick
    have := ready.far
    omega
  have win := Rightward.initial seat.fits (winner.protect mem) mem.old mem.new room off
  have limit : Limited T R B t₀ (W.coord w a) := Rightward.limited seat.fits lit rfl
  have eq := sp.west.coord
  have west := sp.west
  rw [←eq] at west
  have ex := peaceful (ν:=ν) (seat:=seat) sp script (by
    intro r lo hi
    rw [←eq] at lo hi
    have := ready.far
    exact (mem.clear_to room (i:=r) (by omega)).mp
      (winner.lane.clear winner.flight r (by omega) (by omega)))
  rw [←eq] at ex
  exact ⟨ex,h.receipt val written cfg seat winner part west ex rel win limit⟩

end Stamped
end
end GSH.Delivery
