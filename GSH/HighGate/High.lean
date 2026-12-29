module

public import GSH.HighGate.Assigned
public import GSH.HighGate.Elect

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

variable {budget : Nat} {s₀ : GSH.Control.Scales}

namespace Slate
variable (f₁ : Slate e₀ read door data s₀ Θ η budget x₀ w window)

variable (camp : Campaign e₀ read door s₀ Θ η budget)
include camp
include f₁

set_option maxHeartbeats 2100000 in
theorem names :
    ∃ h : Name e₀ μ₂ C₁ encode read door data Θ η x₀ w, h.window=window := by
  obtain ⟨pat,it,sel,zero,due,none⟩ := f₁.assigned camp
  obtain ⟨σ,log₀,used,here⟩ := f₁.entire.locate f₁.visit.alive.1
  obtain ⟨τ,entry,path₃,action,paid⟩ := f₁.destination camp
  have delay : f₁.i<pat.time (f₁.q-f₁.j) := by
    have eq : f₁.i+headAt f₁.history=f₁.routeAt.time f₁.j+headAt (Wire.bare f₁.before) :=
      f₁.link.pos
    have := f₁.delayed
    omega
  let c₃ : Scene e₀.run E₁ read door data W Θ η x₀ w :=
    ⟨f₁.t,f₁.before,f₁.after,f₁.full,f₁.raw,f₁.splitAt,f₁.first,
      f₁.i,f₁.routeAt.time f₁.j,pat.time (f₁.q-f₁.j),f₁.routeAt.time f₁.q,
      (f₁.post.map (·-f₁.j)).map pat.time,f₁.post.map f₁.routeAt.time,
      f₁.aligned,f₁.history,f₁.kept,f₁.v,f₁.start,f₁.log,log₀,σ,used,
      f₁.text,f₁.entire,f₁.link.pos,due,none,here,f₁.visit,f₁.safe camp,delay⟩
  have lane : InLane (F₀.actual f₁.t f₁.valid) W w (primary data) window f₁.origin (pat.time 0) :=
    by rw [zero];exact f₁.lane
  obtain ⟨cut,tag,⟨booked⟩,west,east,order⟩ :=
    bookAt camp.fee sel seat lane D₀ camp.tune camp.common C₁ (c₃.lists e₀.size f₁.valid)
      (c₃.value c₃.i₁) (c₃.value c₃.q₁) action e₀.cfg.size table₀ ν μ₂ c₃.ink encode
  rw [zero] at booked
  rw [←order] at paid
  exact ⟨⟨c₃,window,f₁.origin,cut,tag,f₁.valid,booked,west,east,τ,entry,path₃,paid⟩,rfl⟩

end Slate

namespace Campaign
variable (camp : Campaign e₀ read door s₀ Θ η budget)
include camp

theorem high :
    (chosen e₀ μ₂ C₁ encode read door data Θ η).High R := by
  intro w window offer x₀
  obtain ⟨f₁⟩ := camp.elect (x₀:=x₀) (data:=data) offer
  obtain ⟨h,eq⟩ := f₁.names (μ₂:=μ₂) (C₁:=C₁) (encode:=encode) camp
  exact ⟨h.trial,⟨w,h,rfl⟩,rfl,by rw [←eq];exact h.placed⟩

end Campaign

end
end GSH.HighGate
