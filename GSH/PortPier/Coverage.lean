module

public import GSH.PortPier.Front

@[expose] public section

set_option autoImplicit false
namespace GSH.HighGate
open GSH.Delivery
open GSH.Startup GSH.Rejoin GSH.Return
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y : Int}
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

variable {q' q₁ : Nat} {post' : Option Nat} {F₁ : Seated W F₀ (r₁.circuit N₁)}

open GSH.Endorse GSH.Mixed.Cold.PortPack
open Bidding Journal Hot Beacon
variable {J₁ : Dispatching F₀} {E₁ : Ledger F₀}
    {log log₁ : Journal A M (Record D M V b Aux) g.d}
    {σ τ : RegisterState A M V D b Aux g.d}
    {hist hist' : Replacement p} {u₀' : Program A M V D b Aux g.d}
    {p'' : WellFormed L u''} {l₁ r₀ r₃ q₂ len₁ X₀ cost : Nat}
    {size : PortPack.Sized E₁ (l₁+3)}
    {prompt : F₀.Prompt S (desk F₀ B table₀ ν)}
    {msg : HName p} {age : Mandate p M V}
variable {w₂ : Word A} {o₂ : Run A → Prior → Record D M V b Aux}
    {t₂ : Program A M V D b Aux g.d} {window' origin' : Nat}
    {p₂ : WellFormed L t₂} {prompt₁ : F₀.Prompt S (desk F₀ (r₁.circuit N₁) table₀ ν)}
    {cover : Nat}

open Relocation
variable {i₁ i₂ m fore aft fore₀ aft₀ n₀ m₀ : Nat} {δ₁ δ₂ : Int}
    {uₐ uₑ t₃ t₄ t₅ : Program A M V D b Aux g.d}
    {pa : WellFormed L uₐ} {pe : WellFormed L uₑ} {post₁ post₂ : Option Nat}
open Dossier
variable {base : Nat} {v₀ v₁ v₂ v₃ : Program A M V D b Aux g.d} {ℓ ℓ' : Nat}
    {Θ η : Nat}
open Bridging
variable {Post Fields : Type}
    {Q' : Inquiry (Geom.Symbol A M (Record D M V b Aux) g.d) Fields V}
    {read : Q'.Reader} {door : Interface read Post}
    {data : Run A → Geom.Prior → Record D M V b Aux × Post}
    {x₀ x₁ : V} {actual : Program A M V D b Aux g.d}
    {wa wb wc wd : Wire A M (Record D M V b Aux) Post g.d}
    {μ₂ : Inscription.Labels C₀ (Ink a₀ M V × a₀.Point)}
    {e₀ : Settings seat table₀ ν D₀ slack base l₁ E₁}

variable {voucher : Name e₀ μ₂ C₁ encode read door data Θ η x₀ w}


open GSH.Joining PortFront
variable {budget₀ : Nat}

variable {e₁₀ : Settings F₁ table₀ ν D₀ slack base l₁ E₁}
  {all₀ : Supply e₁₀ μ₂ r₁.wiring encode read door data Θ η budget₀}
variable {ticket : Name e₁₀ μ₂ r₁.wiring encode read door data Θ η x₀ w}

variable {B₀ B₁ : Geom.Group A}
    {desk₀ : Seal e₁₀ data defs} {α₁ : k₁.Opening}
    {arm : N₁.Arm}
    {Z₂ : Panel W w'' T u''} {raw₀ : Trial.Cut A}

variable {β₁ : k₁.Closing}
variable {c₂ : Nat}
namespace Sent
variable (h : Sent ticket w' u')
include h

set_option maxHeartbeats 1000000 in
theorem protection
    (port : Portage F₀ F₁.pins w w' (primary data) ticket.scene.t u'
      ticket.scene.i ticket.a c₂) :
    ∃ m : D.W.Mark, D.W.hitY (((ticket.scene.i₁+(c₂-ticket.scene.i):Nat):Int)-ticket.scene.i₁) m ∧
      PortSignal.Open E₁ l₁ (h.current.script (h.used++h.rest))
        h.current.first ticket.scene.i₁ h.current.start.past m.1 ((ticket.scene.i₁+(c₂-ticket.scene.i):Nat):Int) := by
  have win := ticket.offer.winner.order
  let δ := (ticket.scene.i₁:Int)-ticket.scene.i
  have master : (Relocation.rows E₁ l₁ (erase ticket.scene.log) ticket.scene.i₁
      ticket.scene.source.start.past ticket.scene.source.first δ).left a₀
      (W.coord w ticket.a) := win.1
  have old : ∀ z, (Relocation.rows E₁ l₁ (erase ticket.scene.log) ticket.scene.i₁
      ticket.scene.source.start.past ticket.scene.source.first δ).prior z →
      (ticket.offer.job.requests ticket.offer.slot).prior.1.sees ((W.coord w ticket.a:Int)-z) :=
    win.2.2.2.2.1
  have west := PortSignal.westShift master
  have prior₀ := PortSignal.oldShift old
  have pos : ticket.scene.i≤c₂ := by have := port.far;omega
  have loc : ((ticket.scene.i₁+(c₂-ticket.scene.i):Nat):Int)=(W.coord w ticket.a:Int)+δ := by
    rw [port.coord];unfold δ;omega
  rw [loc,h.play.past,h.play.initial]
  refine ⟨_,?_,PortSignal.supplies e₁₀.cfg.fin e₁₀.ca h.play.formed.valid
    ticket.scene.entire.segment.1 ?_ h.play.smooth.symm h.arrived ticket.scene.visit.alive west prior₀⟩
  · rw [show (W.coord w ticket.a:Int)+δ-ticket.scene.i₁=(W.coord w ticket.a:Int)-ticket.scene.i by
      unfold δ;omega]
    exact win.2.2.1.exactY
  rw [←h.play.initial]
  exact Cold.Pending.clear h.current.past _

end Sent
end
end GSH.HighGate

