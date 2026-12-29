module

public import GSH.Settling.Balance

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

structure Dates (E₁ : Ledger F₀)
    (log : Journal A M (Record D M V b Aux) g.d) (i q : Nat) : Prop where
  life : block (F₀.changed log) q≤block (F₀.changed log) i+capacity p
  wait : block (F₀.changed log) i+(E₁.times.near+E₁.times.delay)≤block (F₀.changed log) q
  mature : block (F₀.changed log) i+E₁.times.mature≤block (F₀.changed log) q

structure Comparisons (E₁ : Ledger F₀)
    (log : Journal A M (Record D M V b Aux) g.d) (i q : Nat)
    (plan : Mandate p M V) : Prop where
  weak : ∀ a c : PortRef A M V D b Aux g.d, a.Own c L (erase log) →
    Bidding.Nearby (F₀.changed log) E₁.times.near i a.output c.output →
    ¬E₁.pilot.Qualified E₁.radius log a.output
  low : ∀ a : PortRef A M V D b Aux g.d, a.Open L (erase log) →
    i<a.output → a.output<q →
    block (F₀.changed log) i+E₁.times.near<block (F₀.changed log) a.output →
    Beacon.Signed a₀ (E₁.voice.row (erase log) i) a.column
  high : ∀ l, Attend (F₀.changed log) l → i<l → l<q →
    ¬(plan.aim.general ∧ block (F₀.changed log) q=block (F₀.changed log) l) →
    Beacon.Signed a₀ (E₁.voice.row (erase log) i) (E₁.voice.column (erase log) l)

structure Confirmed (J₁ : Dispatching F₀) (E₁ : Ledger F₀)
    (σ : RegisterState A M V D b Aux g.d) (t₀ : Program A M V D b Aux g.d)
    (k r : Nat) (bid : Bid p M V) : Prop where
  left : FirstGap t₀ k
  right : FirstGap t₀ r
  visit : Attend (F₀.changed (σ.script t₀)) (σ.position t₀ k)
  order : k<r
  applied : σ.Eligible J₁ E₁ t₀ k r bid
  regular : bid.plan.mode≠Pay.Mode.terminalV

namespace Confirmed
variable (h : Confirmed J₁ E₁ σ t₀ k r bid)
include h

theorem valid : Almanac.permitted L (σ.script t₀) := h.applied.1.perm

theorem notice :
    (σ.sample J₁ E₁ t₀).notice (k+1)=
      (Message.high (E₁.voice.row (erase (σ.script t₀)) (σ.position t₀ k))
        (E₁.voice.column (erase (σ.script t₀)) (σ.position t₀ k))).notice (k+1) := by
  rw [Archive.query h.left,E₁.high_at h.valid h.visit]
  have eq : E₁.untilAt σ.past t₀ k=k := by
    rw [Ledger.untilAt,ite_eq_left h.left,E₁.plain,local_point _ h.left]
    change ¬(E₁.announce (σ.script t₀) (σ.position t₀ k)).isSlot
    rw [E₁.high_at h.valid h.visit];exact id
  rw [eq]

theorem present : ((σ.sample J₁ E₁ t₀).notice (k+1)).present := by rw [h.notice];trivial

theorem kind : (σ.sample J₁ E₁ t₀).kind (k+1)=.visit := by
  rw [Booklet.visit,h.notice]
  exact ⟨Nat.succ_ne_zero _,id⟩

theorem say : (σ.sample J₁ E₁ t₀).request (k+1) =
    Shots.report F₀ σ.past (F₀.writer σ.past (Capsule.still _))
      (E₁.times.near+E₁.times.delay) t₀ (k+1) r bid :=
  Dispatching.charge h.applied.1

end Confirmed
end
end GSH.Settling
