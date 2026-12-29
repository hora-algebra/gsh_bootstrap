module

public import GSH.HighGate.WestRead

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

variable {budget : Nat}

namespace Name
variable (h : Name e₀ μ₂ C₁ encode read door data Θ η x₀ w)

theorem place_point :
    W.coord w h.a+headAt h.scene.history=h.point+headAt (Wire.bare h.scene.before) := by
  have := h.earlier
  have := h.broad.order
  unfold point
  omega

theorem point_order : h.scene.i₁≤h.point ∧ h.point≤h.scene.q₁ := by
  have := h.place_point
  have := h.scene.startAt
  have := h.scene.endAt
  have := h.broad.order
  have := h.offer.recipient.later
  omega

theorem original (room : inwardSpace s g C budget) :
    Relocation.Link F₀ h.scene.t
      (Wire.bare h.scene.before++(cutSeal (Wire.bare h.scene.after)).1)
      (erase h.scene.log) (headAt (Wire.bare h.scene.before)) (headAt h.scene.history)
      h.scene.i h.scene.i₁ budget budget := by
  have late := Late.restart e₀.cfg.fin e₀.cfg.atLast h.scene.aligned.left
    h.scene.kept.1 h.scene.aligned.right.split.1 (h.scene.aligned.nonempty h.broad)
  rw [h.scene.splitAt,h.scene.text]
  exact h.scene.aligned.link h.broad e₀.cfg.fin room room late h.scene.startAt

theorem pointCost : (F₀.line h.scene.t).clock s.δ (W.coord w h.a)≤
    (F₀.line h.scene.t).clock s.δ h.scene.i+245*s.δ := by
  have route := h.offer.winner.assessed.site
  have late := Nat.le_trans route.above route.visible.after
  unfold GSH.Sites.front at late
  exact Nat.le_trans ((F₀.line h.scene.t).ordered s.δ (by omega)) route.short

theorem fees (room : inwardSpace s g C budget) (big : 110*p.L.H≤budget)
    (fee : 245+wireLead p≤100*p.L.H) :
    (F₀.line (erase h.scene.log)).clock s.δ h.scene.q₁≤
      (F₀.line (erase h.scene.log)).clock s.δ h.scene.i₁+110*p.L.H*s.δ ∧
    (F₀.line (erase h.scene.log)).clock s.δ h.point+wireLead p*s.δ≤
      (F₀.line (erase h.scene.log)).clock s.δ h.scene.q₁ := by
  have lnk := h.original room
  have lo : 2≤budget := by have := e₀.long;omega
  obtain ⟨first,last⟩ := h.offer.time
  rw [←Nat.mul_assoc] at first last
  have limit := Nat.le_trans last (Nat.add_le_add_left (Nat.mul_le_mul_right s.δ big) _)
  have full := lnk.costOf lo (Nat.le_of_lt h.scene.delay) h.scene.endAt limit
  have earlier := h.offer.recipient.later
  have mark := lnk.costOf lo h.broad.order h.place_point
    (Nat.le_trans ((F₀.line h.scene.t).ordered s.δ earlier) limit)
  have payment := Nat.mul_le_mul_right s.δ fee
  rw [Nat.add_mul] at payment
  have := h.pointCost
  omega

end Name

theorem late_cost (ok : WellFormed L v₀) (ok' : WellFormed L v₁)
    (past : Inward F₀ v₀ v₁ q k) (early : i≤q)
    (amount : (F₀.line v₀).clock s.δ i+wireLead p*s.δ≤(F₀.line v₀).clock s.δ q) :
    q<F₀.stop v₁ ∧
    (F₀.line v₁).clock s.δ i+wireLead p*s.δ≤(F₀.line v₁).clock s.δ q := by
  obtain ⟨x,px,after,va,vb,sa,_⟩ := past
  have common : (F₀.line v₀).Exposed (F₀.line v₁) x := Timeline.exposed (A:=F₀.actual v₀ ok) (B:=F₀.actual v₁ ok')
    (P:=F₀.P) (o:=F₀.o v₀) (o':=F₀.o v₁) px va vb rfl rfl sa
  refine ⟨Nat.lt_trans after vb,?_⟩
  rw [←common.clock sa (Nat.le_trans early (Nat.le_of_lt after)),←common.clock sa (Nat.le_of_lt after)]
  exact amount

end
end GSH.HighGate
