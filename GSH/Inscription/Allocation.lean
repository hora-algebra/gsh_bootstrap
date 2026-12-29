module

public import GSH.Inscription.Clear
public import GSH.Mixed.Geom.DeepPort
public import GSH.Mixed.Geom.DeepMemory

@[expose] public section

/-! All three types of winning high tags have the same interface.
The indexed label and call are read directly from the tag. -/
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


structure Stamped (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (C₁ : Wiring.Harness C₀ π) (table : Y → Intervals.Table s S) (ν : Int)
    (W : Control R) (w : Word A) (o : Run A → Prior → Y)
    (t : Tape A M Y g.d) (window origin i a : Nat)
    (name : Dispatch.Call p M V) (assign : S.tag → Int → Int → Z)
    (h₀ : S.tag) : Prop where
  command : S.read h₀=name
  valid : (Boundary.Key W w a ∧ ∃ y, Still F B C₁ table ν t i (W.coord w a) h₀ y) ∨
    ∃ x ρ f r G₀ β y e α a₂ v₀ v₂, x≤i+Circuit.threshold S ∧
      Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂

structure Allocation (seat : Seated W F₀ B) (C₁ : Wiring.Harness C₀ π)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ : Inscription.Labels C₀ X) (ξ : X) (assign : S.tag → Int → Int → Z)
    (w : Word A) (o₀ : Run A → Prior → Record D M V b Aux) (window origin : Nat)
    (t₀ : Program A M V D b Aux g.d) (p₀ : WellFormed L t₀)
    (path : Path (F₀.line t₀)) (costs slack j q : Nat) (post : Option Nat)
    (anchors : Dispatch.Lists p) (input output : V) (action : HAction p M V)
    (D₀ : Dispatch.Clock D lamp₀) where
  turn : Bool
  target : Nat
  job : Instructions D M V
  slot : Fin l₀
  cut : Nat
  miss : Nat → Prop
  span₀ : Nat → Prop
  j₀ : Int
  Q : Fin l₀ → Int → Prop
  tag : S.tag
  funds : Reserve F₀ t₀ p₀ path costs slack j q post anchors miss span₀ input output action
    D₀ turn target job
  winner : Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ (path.time j) window origin target costs
    turn job (Bidding.queried anchors F₀ t₀ miss (path.time j) target costs) D₀ Q j₀ slot cut
  member : span₀ (W.coord w cut)
  ink : μ.stamp tag=ξ
  sent : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin (path.time j) cut job.call assign tag

end
end GSH.Delivery
