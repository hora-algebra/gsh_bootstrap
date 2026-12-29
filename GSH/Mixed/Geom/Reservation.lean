module

public import GSH.Mixed.Geom.Delivery

@[expose] public section

/-! A fully allocated physical response on one known raw corridor.
The angular supply may be chosen after seeing the job, bit and
arrival. The calibration depends only on the prescribed invisible
slot mask. -/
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

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V} {seat : Seated W F₀ B}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


structure Allowance (B : Circuit γ C₀ N) (W : Control R)
    (s : GSH.Sites.Scale) (costs slack : Nat) : Prop where
  localFit : B.Local
  depth : 100*(s.R:Int)≤B.Ys
  margin : (seamMargin W:Int)≤10000*P.pad
  limit : 4*(S.F.N.toNat+slack+1)<s.g
  tiny : slack≤s.R
  ranks : Ranks p s.δ s.g
  large : p.L.d+100≤p.L.H
  cap : Bidding.Capacity p costs l₀ s

structure Reserve (F₀ : Almanac T R s C L (Record D M V b Aux))
    (t₀ : Program A M V D b Aux g.d) (p₀ : WellFormed L t₀)
    (path : Path (F₀.line t₀)) (costs slack j q : Nat) (post : Option Nat)
    (anchors : Dispatch.Lists p) (miss span₀ : Nat → Prop)
    (input output : V) (action : HAction p M V)
    (D₀ : Dispatch.Clock D lamp₀) (turn : Bool) (target : Nat) (J₀ : Instructions D M V) :
    Prop where
  place : Placed (F₀.actual t₀ p₀) p (path.time j) slack target span₀ turn
  job : J₀.For (Bidding.queried anchors F₀ t₀ miss (path.time j) target costs)
    path s.δ j q target post turn input output action
  offer : Bidding.Offered F₀ t₀ miss (path.time j) target costs turn J₀ anchors D₀

def Granted (seat : Seated W F₀ B) (w : Word A)
    (o₀ : Run A → Prior → Record D M V b Aux) (window origin : Nat)
    (t₀ : Program A M V D b Aux g.d) (p₀ : WellFormed L t₀)
    (path : Path (F₀.line t₀)) (costs slack j q : Nat) (post : Option Nat)
    (anchors : Dispatch.Lists p) (miss span₀ : Nat → Prop)
    (input output : V) (action : HAction p M V)
    (D₀ : Dispatch.Clock D lamp₀) (j₀ : Int)
    (asks : Dispatch.Call p M V → Fin l₀ → Int → Prop) :=
  ∃ turn target J₀ l c,
    Reserve F₀ t₀ p₀ path costs slack j q post anchors miss span₀ input output action
      D₀ turn target J₀ ∧
    Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ (path.time j) window origin target costs turn J₀
      (Bidding.queried anchors F₀ t₀ miss (path.time j) target costs) D₀ (asks J₀.call) j₀ l c ∧
    span₀ (W.coord w c)

namespace Reserve
variable (funds : Reserve F₀ t₀ p₀ path costs slack j q post anchors miss span₀ input output
      action D₀ turn target J₀)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j))
include funds lane

theorem grant
    (spares : Nonempty (D₀.Spares J₀.requests (line R.letter (letters t₀))
      s.δ π.d j₀ (asks J₀.call)))
    (start : 0≤j₀)
    (each : ∀ l e, asks J₀.call l e → Bidding.presentAt F₀ seat.pins w o₀ t₀
      (path.time j) origin miss span₀ e) :
    Granted seat w o₀ window origin t₀ p₀ path costs slack j q post anchors miss span₀
      input output action D₀ j₀ asks := by
  obtain ⟨l,c,win,member⟩ :=
    seat.deliver lane funds.place.places funds.offer spares start each
  exact ⟨turn,target,J₀,l,c,funds,win,member⟩

theorem high (size : Fits F₀ B) (init : span₀ (path.time j)) :
    F₀.highOK S t₀ (path.time j) := by
  have site := funds.place.places.ready init
  have := Nat.le_trans site.above site.visible.after
  unfold GSH.Sites.front at this
  have := F₀.space.facts
  have := F₀.space.large
  have := S.F.level (Nat.le_refl K.n)
  have := size.width
  refine ⟨p₀,⟨lane.live,lane.site⟩,?_,site.visible.live,rfl⟩
  change path.time j+S.widthAt≤(F₀.actual t₀ p₀).line.next (path.time j)
  unfold Station.widthAt
  omega

end Reserve
end
end GSH.Startup
