module

public import GSH.Settling.Ticket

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

def offer (J₁ : Dispatching F₀) (σ : RegisterState A M V D b Aux g.d)
    (t₀ : Program A M V D b Aux g.d) (i : Nat) (ahead : Out p M V)
    (msg : HName p) (a r : Nat) :=
  Almanac.payoff (T:=T) t₀ a r (ticket J₁ (σ.script t₀) i ahead msg)

namespace Authorized
variable (ok : Authorized F₀ J₁.S J₁.B (erase (σ.script t₀)) i x₀ q past ahead post msg)
include ok

theorem later : i<x₀ :=
  ok.next ▸ (F₀.line (erase (σ.script t₀))).next_adv i

theorem submit (visit : Attend (F₀.changed (σ.script t₀)) i) (lt : x₀<q)
    (pass : E₁.permittedStart σ.start.past (headAt σ.past) (σ.script t₀) σ.first i)
    (left : FirstGap t₀ k) (first : σ.position t₀ k=i)
    (start : FirstGap t₀ a) (thenAt : σ.position t₀ a=x₀)
    (endAt : FirstGap t₀ r) (last : σ.position t₀ r=q) :
    J₁.applyFor E₁ σ.past σ.start t₀ (k+1) r (offer J₁ σ t₀ i ahead msg a r) := by
  have late : σ.first≤i := first ▸ (bounds σ.past t₀ k).1
  have low : headAt σ.past≤x₀ := thenAt ▸ (bounds σ.past t₀ a).1
  have le : k≤a := by
    apply Classical.byContradiction
    intro h
    have x : σ.position t₀ a≤σ.position t₀ k := point_order _ _ (by omega)
    have := ok.later
    omega
  refine ⟨a,ticket J₁ (σ.script t₀) i ahead msg,Dispatching.ordered_slot.mpr ⟨?_,left,start,le,?_⟩,
    ⟨ok.valid.1,?_,start,.inl ⟨endAt,?_,?_⟩⟩,rfl⟩
  · change E₁.permittedStart σ.start.past _ (σ.script t₀) σ.first (σ.position t₀ k)
    rwa [first]
  · change J₁.all (σ.script t₀) (σ.position t₀ k) (σ.position t₀ a)=_
    rw [first,thenAt];exact ok.request visit
  · change (Mandate.high ahead.1.action msg.goal).valid
    unfold HName.goal
    cases msg.rank <;> trivial
  · change Attend (F₀.changed (σ.script t₀)) (σ.position t₀ a)
    rw [thenAt];exact ok.attend visit late
  · change (ticket J₁ (σ.script t₀) i ahead msg).plan.aim.Moves (F₀.changed (σ.script t₀))
      s.δ (σ.position t₀ a) (σ.position t₀ r)
    rw [thenAt,last];exact (current_moves low).mpr (ok.moves lt)

end Authorized
end
end GSH.Settling
