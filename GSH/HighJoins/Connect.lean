module

public import GSH.HighJoins.Reject
public import GSH.Mixed.Geom.ShoreEnd
public import GSH.Mixed.HHAt

@[expose] public section

set_option autoImplicit false
namespace GSH.HighJoins
open GSH.HighGate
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
open GSH.Joining
variable {budget : Nat} {s₀ : GSH.Control.Scales}
    {config : Settings F₁ table₀ ν D₀ slack base l₁ E₁}
    {h₂ : Name config μ₂ r₁.wiring encode read door data Θ η x₀ w}
    {h₃ : Name config μ₂ r₁.wiring encode read door data Θ η x₁ w₂}
    {pivot price₀ price₁ pos₀ pos₁ cut₂ : Nat}

namespace Pair.Aligned
variable {duo : Pair h₂ h₃ decode w' w'' u' u'' b' budget} (h : duo.Aligned k)
include h

set_option maxHeartbeats 1620000 in
theorem connects (pkg : Profile config μ₂ encode decode read door data defs Θ η budget)
    (yes : duo.Matched) (sent₁ : Sent h₃ w'' u'') :
    MatchedLinks F₀ S (desk F₀ (r₁.circuit N₁) table₀ ν)
      (erase (sentRun sent₁)) (erase duo.run)
      h₃.scene.i₁ h₂.scene.i₁ h₃.point duo.position k := by
  obtain ⟨y,together⟩ := yes.meet
  obtain ⟨z,l,r⟩ := h.share
  have left := l.cost
  have right := r.cost
  have shared := (l.pair r config.cfg.fin config.cfg.atLast).same
  have donor : erase (sentRun sent₁)=openedTape h₃.scene.history duo.held.tail :=
    (duo.held_eq sent₁).trans duo.opened₁
  rw [←donor] at left shared
  rw [←duo.opened₂] at right shared
  have big := pkg.budget₂
  have front := sent₁.play.nextLink (duo.held_link sent₁) big (by omega) h₃.place_point left
  have back := duo.sent.play.nextLink (duo.linked pkg).1 big (by omega) duo.point_eq right
  refine together.restartHH config.cfg pkg.panel pkg.panel D₀ front back ?_ ?_
    yes.point yes.free shared (together.first_far config.cfg)
  · exact ⟨_,_,_,duo.held.splitAt,(duo.held_eq sent₁).trans duo.held.text,rfl,rfl,
      duo.held.aligned,h₃.scene.kept⟩
  exact ⟨_,_,_,duo.sent.splitAt,duo.sent.text,rfl,rfl,duo.sent.aligned,h₂.scene.kept⟩

end Pair.Aligned

end
end GSH.HighJoins
