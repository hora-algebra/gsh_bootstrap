module

public import GSH.Settling.Authorize
public import GSH.Mixed.RoadAim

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

def ticket (J₁ : Dispatching F₀) (log : Journal A M (Record D M V b Aux) g.d)
    (i : Nat) (ahead : Out p M V) (msg : HName p) : Ticket p M V :=
  ⟨.high ahead.1.action msg.goal,(F₀.steady J₁.S J₁.B (erase log) i).amount⟩

namespace Authorized
variable (ok : Authorized F₀ J₁.S J₁.B (erase (σ.script t₀)) i x₀ q past ahead post msg)
include ok

theorem request (visit : Attend (F₀.changed (σ.script t₀)) i) :
    J₁.all (σ.script t₀) i x₀=some (ticket J₁ (σ.script t₀) i ahead msg) := by
  rw [J₁.high_visit ok.valid.1 visit]
  apply Almanac.h_valid.mpr
  obtain ⟨k,rank,eq⟩ := ok.rank
  refine ⟨visit,ok.next,k,rank,?_⟩
  unfold highResult highTicket ticket
  rw [ok.desk]
  simp only [Dispatch.pair,eq,ite_eq_left ok.route.1]

theorem attend (visit : Attend (F₀.changed (σ.script t₀)) i) (late : σ.first≤i) :
    Attend (F₀.changed (σ.script t₀)) x₀ := by
  have live := ok.valid.2.2.2.1
  rw [ok.next] at live
  have eq : (F₀.changed (σ.script t₀)).next i=x₀ :=
    (Journal.next _ σ.past t₀ late).trans ok.next
  exact Orbit.add visit (.one live eq)

theorem moves (lt : x₀<q) :
    (ticket J₁ (σ.script t₀) i ahead msg).plan.aim.Moves (F₀.line (erase (σ.script t₀))) s.δ x₀ q := by
  refine ⟨lt,?_,ok.route.2,Aim.left_none rfl⟩
  have live := ok.valid.2.2.2.1
  have v := (F₀.line (erase (σ.script t₀))).iterate_sites (p:=i) (n:=1) (by omega) live
  rw [←ok.next]
  exact ⟨live,v⟩

end Authorized
end
end GSH.Settling
