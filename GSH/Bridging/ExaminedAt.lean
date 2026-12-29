module

public import GSH.Bridging.VotesAt
public import GSH.Bridging.Examined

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

set_option maxHeartbeats 1600000 in
theorem examinedAt (r₂ : Booked F₁ r₁.wiring table₀ ν μ₁ encode D₀ costs slack w₂ o₂ t₂
    window' origin' i' a' q' post' (inventory size p₂ pe i' i₂ hist' r₃ δ₂) ξ' h₁)
    (cfg : Scheme F₀ (r₁.circuit N₁) W slack)
    (sp : Spliced F₀ F₁.pins w w' o' t₀ u' i a b' (Dispatch.bit s (S.east h₀).2))
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (sp₂ : Spliced F₀ F₁.pins w₂ w'' o'' t₂ u'' i' a' a' (Dispatch.bit s (S.east h₁).2))
    (mem : Remembered F₀ t₂ u'' i' (W.coord w₂ a') (Dispatch.bit s (S.east h₁).2))
    (time : q'+W.coord w' b'=q₁+W.coord w₂ a')
    (inward : inwardSpace s g C (cover+100))
    (low : 110*p.L.H≤cover)
    (scope₀ : cover≤PortPack.scope (PortPack.budget p (l₁+3) E₁.radius))
    (voice : E₁.voice=F₀.voices a₀ prompt₁)
    (d : Relocation.Span F₀ u' t₃ (erase log) n m i i₁ q₁ q₂)
    (visit : Attend (F₀.changed log) i₁)
    (wait : Cold.Pending log i₁)
    (ok : Authorized F₀ S (desk F₀ (r₁.circuit N₁) table₀ ν) (erase log) i₁ X₀ q₂
      (S.west h₀) (S.east h₁) post₁ msg)
    (atA : F₀.anchor S (desk F₀ (r₁.circuit N₁) table₀ ν) (erase log) i₁+n=
        Bidding.arrivalAt F₀ W w' u' b' (Dispatch.bit s (S.east h₁).2)+m)
    (offer : arrivalAt F₀ W w'' u'' a' (Dispatch.bit s (S.east h₁).2)=r₂.target)
    (weak : ∀ a c : PortRef A M V D b Aux g.d, a.Own c L (erase log) →
      Nearby (F₀.changed log) E₁.times.near i₁ a.output c.output →
      ¬E₁.pilot.Qualified E₁.radius log a.output) :
    Comparisons E₁ log i₁ q₂ age := by
  have limit := Nat.le_trans r₂.time.2 (Nat.add_le_add_left
    (show 110*(p.L.H*s.δ) ≤ cover*s.δ by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ low) _)
  have day := r₂.winner.day mem cfg.fin cfg.atLast cfg.laws inward limit sp.assessed past
    sp₂.west.coord.symm time
  apply votesAt day d scope₀ voice visit wait ok r₂.stamp.command r₂.orders _ weak
  have read := Bidding.EastReading.of_twin cfg.fin sp.assessed.high.fit past
  have eq := read.offers (Dispatch.bit s (S.east h₁).2)
  change (arrivalAt F₀ W w' u' b' (Dispatch.bit s (S.east h₁).2) : Int)=
    arrivalAt F₀ W w'' u'' a' (Dispatch.bit s (S.east h₁).2) +
      ((W.coord w' b' : Int)-W.coord w'' a') at eq
  rw [←offer,sp₂.west.coord]
  unfold EqAt
  congr 1
  omega


end
end GSH.Bridging
