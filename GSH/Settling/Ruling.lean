module

public import GSH.Settling.Prospect

@[expose] public section

set_option autoImplicit false
namespace GSH.Settling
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

variable {G₂ : Board K H Y g.d} {q' r₁ x₀ x₁ y₀ y₁ : Nat}
    {goal : Call p M V} {req : Pay.Goal} {msg : HName p} {past : In p V} {ahead : Out p M V}
open Mixed.Hot Mixed.Cold.Journal Mixed.Cold.Dossier
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {σ τ : RegisterState A M V D b Aux g.d}
    {log log₁ : Journal A M (Record D M V b Aux) g.d}
    {v₀ v₁ v₂ : Program A M V D b Aux g.d} {l₁ ℓ ℓ' : Nat}
    {ob : Ticket p M V} {bid : Bid p M V}

namespace Authorized
variable (ok : Authorized F₀ J₁.S J₁.B (erase (σ.script t₀)) i x₀ q past ahead post msg)
include ok

theorem confirm (typed : Archive.Typed E₁) (visit : Attend (F₀.changed (σ.script t₀)) i)
    (lt : x₀<q) (past_ok : Archive.allows E₁ σ.start.past (σ.script t₀) σ.first i (E₁.announce (σ.script t₀) i))
    (left : FirstGap t₀ k) (first : σ.position t₀ k=i)
    (start : FirstGap t₀ a) (thenAt : σ.position t₀ a=x₀)
    (endAt : FirstGap t₀ r) (last : σ.position t₀ r=q) :
    Confirmed J₁ E₁ σ t₀ k r (offer J₁ σ t₀ i ahead msg a r) := by
  have start_ok : Archive.accepted J₁ E₁ σ t₀ k := by
    rw [Archive.prior typed ok.valid.1 left,first]
    exact past_ok
  have pass := start_ok.1
  rw [first] at pass
  have earlier : k<r := by
    apply Nat.lt_of_not_ge
    intro h
    have v : σ.position t₀ r≤σ.position t₀ k := point_order _ _ h
    have := ok.later
    omega
  refine ⟨left,endAt,by rwa [first],earlier,
    ⟨ok.submit visit lt pass left first start thenAt endAt last,start_ok.2⟩,?_⟩
  change (Mandate.high ahead.1.action msg.goal).mode≠Pay.Mode.terminalV
  cases msg.goal <;> simp [Mandate.mode]

theorem due (typed : Archive.Typed E₁) (visit : Attend (F₀.changed (σ.script t₀)) i)
    (lt : x₀<q) (past_ok : Archive.allows E₁ σ.start.past (σ.script t₀) σ.first i (E₁.announce (σ.script t₀) i))
    (left : FirstGap t₀ k) (first : σ.position t₀ k=i)
    (start : FirstGap t₀ a) (thenAt : σ.position t₀ a=x₀)
    (endAt : FirstGap t₀ r) (last : σ.position t₀ r=q)
    (dates : Dates E₁ (σ.script t₀) i q)
    (cmp : Comparisons E₁ (σ.script t₀) i q (Mandate.high ahead.1.action msg.goal))
    (openAt : σ.Pending J₁ E₁ t₀ (k+1))
    (funds : σ.admitted F₀ t₀ r (Mandate.high ahead.1.action msg.goal)) :
    σ.Due J₁ E₁ t₀ (k+1) r (offer J₁ σ t₀ i ahead msg a r) := by
  apply (ok.confirm typed visit lt past_ok left first start thenAt endAt last).due _ _ openAt funds
  · rwa [first,last]
  rwa [first,last]

end Authorized
end
end GSH.Settling
