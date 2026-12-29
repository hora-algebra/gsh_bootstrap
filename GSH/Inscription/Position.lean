module

public import GSH.Inscription.Idle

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

variable {angle : a₀.Point} {μ₁ : Inscription.Labels C₀ (X × a₀.Point)}


theorem deliverAt (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (phase : Unified J₀ i angle)
    (place : Places (F₀.actual t₀ p₀) i slack span₀ turn target)
    (offer : Bidding.Offered F₀ t₀ miss i target costs turn J₀ anchors D₀)
    (spares : Nonempty (D₀.Spares J₀.requests (line R.letter (letters t₀)) s.δ π.d j₀ Q))
    (start : 0≤j₀)
    (each : ∀ l e, Q l e → Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin miss span₀ e) :
    ∃ l c, Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ i window origin
      target costs turn J₀ (Bidding.queried anchors F₀ t₀ miss i target costs)
      D₀ Q j₀ l c ∧ span₀ (W.coord w c) ∧ a₀.unit (W.coord w c-i:Int)=angle := by
  rw [seat.fits.scale] at spares
  obtain ⟨S₀⟩ := spares
  obtain ⟨l,c,e₁,winner⟩ := (Bidding.winner (fallback:=False) lane place offer S₀ seat.lamp start
    (fun l h _ => .inl (each l _ h))).resolve_right id
  obtain ⟨c',u,eq,yes,_⟩ := each l _ winner.taken
  have pos := lane.position winner.flight
  have : c'=c := by omega
  refine ⟨l,c,winner,this ▸ yes,?_⟩
  rw [e₁]
  exact phase l _ _ (S₀.calibrated l).1


structure Issued (seat : Seated W F₀ B) (C₁ : Wiring.Harness C₀ π)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ : Inscription.Labels C₀ (X × a₀.Point)) (ξ : X) (assign : S.tag → Int → Int → Z)
    (w : Word A) (o₀ : Run A → Prior → Record D M V b Aux) (window origin : Nat)
    (t₀ : Program A M V D b Aux g.d) (p₀ : WellFormed L t₀)
    (path : Path (F₀.line t₀)) (costs slack j q : Nat) (post : Option Nat)
    (anchors : Dispatch.Lists p) (input output : V) (action : HAction p M V)
    (D₀ : Dispatch.Clock D lamp₀) where
  angle : a₀.Point
  pick : Allocation seat C₁ table₀ ν μ (ξ,angle) assign w o₀ window origin t₀ p₀ path costs slack j q post anchors input output action D₀
  phase : a₀.unit (W.coord w pick.cut-path.time j:Int)=angle
  idle : (S.F.info pick.tag).1≠.positive → Idle N W w pick.cut

end
end GSH.Delivery
