module

public import GSH.Bridging.Donor

@[expose] public section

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

variable {q' q₁ : Nat} {post' : Option Nat} {F₁ : Seated W F₀ (r₁.circuit N₁)}

namespace Donor
variable (h : Donor seat C₁ table₀ ν μ₁ decode costs slack w'' o'' u'' i' a' j' q' post' ξ' h₁)
include h

theorem suffix (cfg : Scheme F₀ B W slack)
    (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' (Dispatch.bit s (S.east h₀).2))
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u') :
    Boundary.Suffix F₀ u'' u' j' (W.coord w' b') := by
  obtain ⟨n,z,old⟩ := h.arm.present
  have yes := h.arm.pure
  have present : j'≤F₀.stop u'' := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) yes.stop)
    (Nat.le_of_lt yes.active.2.2.2.1)
  rw [←h.arm.env.seam] at present ⊢
  exact Boundary.from_twin cfg.atLast cfg.fin yes.active.1 sp.assessed.valid old.fit present past

theorem direct (cfg : Scheme F₀ B W slack) (small : slack≤s.R)
    (room : seamSpace s g C)
    (sp : Bidding.Spliced F₀ seat.pins w w' o' t₀ u' i a b' (Dispatch.bit s (S.east h₀).2))
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (time : q'+W.coord w' b'=q₁+j')
    (paid : HighPair.Direct F₀ S (desk F₀ B table₀ ν) u' i (W.coord w' b') slack
        (pair (S.west h₀) (S.east h₁))) :
    Authorized F₀ S (desk F₀ B table₀ ν) u' i ((F₀.line u').next i) q₁
      (S.west h₀) (S.east h₁) post' (optionAt F₀ u' (S.east h₁) (W.coord w' b') ((F₀.line u').next i)) ∧
      F₀.anchor S (desk F₀ B table₀ ν) u' i=
        Bidding.arrivalAt F₀ W w' u' b' (Dispatch.bit s (S.east h₁).2) := by
  have trans := h.recipient.again (h.suffix cfg sp past) small time
  have good := sp.assessed.high.arrival cfg.fin room sp.east (Dispatch.allowed (S.east h₁).2 s)
  have yes := authorize trans paid (x₀:=(F₀.line u').next i) rfl good.visible
  refine ⟨yes,?_⟩
  obtain ⟨_,order,_⟩ := yes.rank
  have ok := (rank_valid.mp order).1
  rw [Almanac.anchor,ite_eq_left ok]
  exact paid.pick trans.clear

end Donor


end
end GSH.Bridging
