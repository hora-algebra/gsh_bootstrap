module

public import GSH.Bridging.Stored
public import GSH.Bridging.Split
public import GSH.Mixed.Geom.SoftRenew
public import GSH.Settling.Authorize

@[expose] public section

/-! A high order after the actual selection on the original tape.
All fields of the lower assignment are chosen before the order is issued. -/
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

variable {encode : Vetting.Page a₀ b → Z} {decode : Z → Vetting.Page a₀ b}
    {ν₀ : Int} {ξ' : X}
open Settling

structure Booked (seat : Seated W F₀ B) (C₁ : Wiring.Harness C₀ π)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ₁ : Inscription.Labels C₀ (X × a₀.Point)) (encode : Vetting.Page a₀ b → Z)
    (D₀ : Dispatch.Clock D lamp₀) (costs slack : Nat) (w : Word A)
    (o₀ : Run A → Prior → Record D M V b Aux) (t₀ : Program A M V D b Aux g.d)
    (window origin i a q : Nat) (post : Option Nat) (anchors : Dispatch.Lists p)
    (ξ : X) (h₀ : S.tag) where
  valid : WellFormed L t₀
  slot : Fin l₀
  target : Nat
  job : Instructions D M V
  miss : Nat → Prop
  Q : Fin l₀ → Int → Prop
  mark : Int
  winner : Bidding.WinningFlight F₀ seat.pins w o₀ t₀ valid i window origin target costs
    (S.east h₀).2 job (Bidding.queried anchors F₀ t₀ miss i target costs) D₀ Q mark slot a
  orders : job.Ready (Bidding.queried anchors F₀ t₀ miss i target costs) i target
  stamp : Stamped F₀ B C₁ table₀ ν W w o₀ t₀ window origin i a job.call
    (fun _ _ _ => encode (Vetting.page F₀ W w o₀ t₀ origin i costs)) h₀
  ink : Carries μ₁ h₀ ξ i (W.coord w a)
  recipient : Recipient F₀ t₀ (W.coord w a) q (S.east h₀) post slack
  endAt : q<F₀.stop t₀
  time : (F₀.line t₀).clock s.δ i+100*(p.L.H*s.δ)≤(F₀.line t₀).clock s.δ q ∧
    (F₀.line t₀).clock s.δ q≤(F₀.line t₀).clock s.δ i+110*(p.L.H*s.δ)
  idle : (S.F.info h₀).1≠.positive → Idle N W w a


theorem plenty (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
    (old : WellFormed L t₀) (big : 2≤p.L.H) :
    (F₀.line t₀).next (path.time j)<path.time q := by
  have m := (F₀.actual t₀ old).metric
  have bound : (F₀.line t₀).clock s.δ ((F₀.line t₀).next (path.time j))≤
      (F₀.line t₀).clock s.δ (path.time j)+100*s.δ :=
    m.cost_high (path.live _ (Nat.le_of_lt sel.live_left))
  apply Nat.lt_of_not_ge
  intro late
  have := (F₀.line t₀).ordered s.δ late
  have better := sel.selected.band.1
  unfold Path.cost at better
  have := Nat.mul_le_mul_right s.δ big
  have := F₀.space.facts
  omega

end
end GSH.Bridging
