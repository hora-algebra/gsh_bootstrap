module

public import GSH.Bridging.ExaminedAt
public import GSH.Bridging.Checked
public import GSH.Relocation.Rejects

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
open Dossier
variable {base : Nat} {v₀ v₁ v₂ : Program A M V D b Aux g.d} {ℓ ℓ' : Nat}
    (e₀ : Settings F₁ table₀ ν D₀ slack base l₁ E₁)

include e₀



set_option maxHeartbeats 2600000 in
theorem Settings.checkedAt (r₀' : Booked F₁ r₁.wiring table₀ ν μ₁ encode D₀ E₁.times.near slack w o₀ t₀
    window origin i a q post (inventory e₀.size p₀ pa i i₁ hist r₀ δ₁) ξ h₀)
    (r₂ : Booked F₁ r₁.wiring table₀ ν μ₁ encode D₀ E₁.times.near slack w₂ o₂ t₂
    window' origin' i' a' q' post' (inventory e₀.size p₂ pe i' i₂ hist' r₃ δ₂) ξ' h₁)
    (h : Donor F₁ r₁.wiring table₀ ν μ₁ decode E₁.times.near slack w'' o'' u'' i' a' (W.coord w₂ a') q' post' ξ' h₁)
    (read : ∀ x, decode (encode x)=x)
    (same : WestData W w a o₀ o')
    (tagged : PanelRead N₁ W defs o'') (other : PanelRead N₁ W defs o')
    (sp : Spliced F₀ F₁.pins w w' o' t₀ u' i a b' (Dispatch.bit s (S.east h₀).2))
    (past : TwinSuffix T W w'' w' a' b' o'' o' u'' u')
    (sp₂ : Spliced F₀ F₁.pins w₂ w'' o'' t₂ u'' i' a' a' (Dispatch.bit s (S.east h₁).2))
    (mem : Remembered F₀ t₂ u'' i' (W.coord w₂ a') (Dispatch.bit s (S.east h₁).2))
    (time : q'+W.coord w' b'=q₁+W.coord w₂ a')
    (d : Relocation.Link F₀ u' t₃ (erase log) n m i i₁ fore aft)
    (range : Relocation.Span F₀ u' t₃ (erase log) n m i i₁ q₁ q₂)
    (lo : Bidding.spread E₁.times.near+2202≤fore) (hi : Bidding.spread E₁.times.near+2200≤aft)
    (clip : SamePast u' t₃ (W.coord w' b'+Trial.reach g))
    (bound : b≤L)
    (center : EqAt a₀ δ₁ i i₁)
    (smooth : Smooth R.letter uₐ (erase log) i₁)
    (owed : Unpaid F₀ log k i₁ E₁.radius)
    (pending : Cold.Pending log r₀) (late : r₀≤i₁)
    (visit : Attend (F₀.changed log) i₁)
    (ok : Authorized F₀ S (desk F₀ (r₁.circuit N₁) table₀ ν) (erase log) i₁ X₀ q₂
      (S.west h₀) (S.east h₁) post₁ msg)
    (atA : F₀.anchor S (desk F₀ (r₁.circuit N₁) table₀ ν) (erase log) i₁+n=
        Bidding.arrivalAt F₀ W w' u' b' (Dispatch.bit s (S.east h₁).2)+m) :
    Archive.allows E₁ hist log r₀ i₁ (E₁.announce log i₁) ∧
    Comparisons E₁ log i₁ q₂ age := by
  have pass := r₂.winner.refresh mem sp₂ F₁.lamp e₀.cfg.fin e₀.inward e₀.spread
  have clear := settled r₀' h read e₀.cfg e₀.room sp past same tagged other sp₂.assessed pass.clear
  have ready := Booked.resulting e₀.cfg.fin e₀.room sp (S.east h₁).2
  constructor
  · exact Relocation.permitted e₀.cfg.fin e₀.ca e₀.voice visit ok pending smooth
      r₀'.stamp.command center r₀'.orders
  have start : Cold.Pending log i₁ := fun _ e => pending _ (Nat.lt_of_le_of_lt late e)
  apply examinedAt r₂ e₀.cfg sp past sp₂ mem time e₀.inward (by unfold coverAt;omega)
    (cover_scope ..) e₀.voice range visit start ok atA pass.offer
  rw [e₀.pilots,e₀.radius]
  rw [e₀.radius] at owed
  exact d.rejects ready owed visit bound F₁.lamp e₀.wide lo hi clip sp.east clear


end
end GSH.Bridging
