module

public import GSH.Bridging.Question

@[expose] public section

/-! A single row is prepared before the choice among possible cut
positions. Every positive choice uses the same original maximal run. -/
set_option autoImplicit false
namespace GSH.Bridging
open GSH.Delivery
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

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}

variable {h₁ : S.tag}


open GSH.Fixture
variable {e₁ : Fixture.Line C₀ lamp₀} {k₁ : Fixture.First e₁} {r₁ : Fixture.Level k₁}
    {N₁ : r₁.System Z c₀} {defs : Fixture.Defaults D M V}
variable {b₀ : Nat}

open Boundary Meetings
variable {Z₀ : Panel W w T t₀} {Z₁ : Panel W w' T u'}
    {d₀ : PortRef A M V D b Aux g.d} {a₁ : A}


def front (g : RawScale) (origin : Nat) (G : Run A) :=
  G.lo≤origin+g.d ∧ origin+3*g.d≤G.hi

def row (W : Control R) (w : Word A) (o₀ : Run A → Prior → Record D M V b Aux)
    (T : Action A M V) (t₀ : Program A M V D b Aux g.d) (L origin i : Nat) :
    Questions b :=
  fun ξ => ∃ U : Panel W w T t₀, U.Actual o₀ ∧ front g origin U.run ∧
    mayJoin L t₀ i U.start U.frame.startTrim ξ

theorem exact_row (old : Z₀.Actual o₀) (yes : front g origin Z₀.run) :
    row W w o₀ T t₀ L origin i=mayJoin L t₀ i Z₀.start Z₀.frame.startTrim := by
  funext x
  apply propext
  constructor
  · rintro ⟨U,act,hit,m⟩
    have eq := old.same_run act (Z₀.ok.run.unique U.ok.run (by unfold front at *;omega))
    rwa [←eq] at m
  exact fun m => ⟨Z₀,old,yes,m⟩

variable {G₀ : Run A} {α β : Int} {a₂ : H} {v₀ v₂ : N.Arm}

theorem near_front (live : Accepted F₀ B C₁ W w o₀ t₀ window origin i a
    x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂)
    (seat : Seated W F₀ B) (size : Stage F₀ B W)
    (flight : Geom.Flight seat.pins w s origin a) (slot : Fin l₀) :
    front g origin G₀ ∧ Shifted seat.pins w a G₀ := by
  obtain ⟨old,_,late⟩ := live.land.shifted seat live.lane flight (live.hit slot)
  have eq := live.lane.position flight
  have := live.land.offset eq
  have := Periods.limits S
  have := live.move.far
  have := size.scale;have := size.interval;have := size.reach
  have := B.wide;have := size.wide;have := F₀.space.facts
  exact ⟨⟨by omega,by omega⟩,old⟩

end
end GSH.Bridging
