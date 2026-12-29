module

public import GSH.Bridging.Row

@[expose] public section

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

variable {b₁ : Nat} {val : Questions b}
def Filed (W : Control R) (P₀ : Pins W)
    (T : Action A M V) (w : Word A) (o₀ : Run A → Prior → Record D M V b Aux)
    (t₀ : Program A M V D b Aux g.d) (L i a b' : Nat) (val : Questions b) :=
  ∀ U : Panel W w T t₀, Occupies P₀ o₀ U a b' → U.frame.kind≠.passive →
    (NoSplit L t₀ i ↔ ¬(U.frame.kind.left=false ∧ U.frame.kind.right ∧ val U.ref.saved.x))

theorem file (size : Stage F₀ B W)
    (h : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin i a name assign h₀)
    (seat : Seated W F₀ B)
    (winner : Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ i window origin target costs
      turn J₀ anchors D₀ Q j₀ slot a)
    (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ)
    (same : WestData W w a o₀ o') :
    Filed W seat.pins T w' o' u' L i a b' (row W w o₀ T t₀ L origin i) := by
  intro U part on
  have meeting := sp.assessed.high
  have hit := meeting.appears part on
  rcases h.valid with ⟨key,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,live⟩
  · exact (meeting.key_clear (transferKey key sp.west.prefixRaw) U part.actual hit).elim
  obtain ⟨early,motion⟩ := near_front live seat size winner.flight slot
  obtain ⟨Z,act,id⟩ := Panel.at_run (t:=t₀) winner.lane.text motion.support
  rw [←id] at motion early
  have old := winner.assessed.high
  have past := old.high.departure old.before old.after winner.lane.text
  have sight := old.before.sight past.balance.live past.guard (by
    have := winner.assessed.guard
    have := Nat.le_mul_of_pos_right (2*g.base) g.positive
    omega)
  obtain ⟨_,_,left,trim⟩ := motion.same_panel part.motion act part.actual sight sp.west.prefixRaw same
  have entry : Z.start=U.start := by rw [Panel.start,Panel.start,left]
  have step := meeting.first_role part.actual hit
  have large : 3*g.d<L := by have := F₀.space.facts;omega
  rw [exact_row act early,entry,trim]
  exact applies step large sp.west.past

end
end GSH.Bridging
