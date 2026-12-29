module

public import GSH.Bridging.Booking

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


set_option maxHeartbeats 1200000 in
theorem bookAt (fee : Allowance B W s costs slack)
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
    (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j))
    (D₀ : Dispatch.Clock D lamp₀) (tune : Pilot.Tune P lamp₀)
    (common : Pilot.Common lamp₀ π.d K.τ B.num)
    (C₁ : Wiring.Harness C₀ π) (anchors : Dispatch.Lists p)
    (input output : V) (action : HAction p M V)
    (size : Stage F₀ B W)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ : Inscription.Labels C₀ (X × a₀.Point)) (ξ : X) (encode : Vetting.Page a₀ b → Z) :
    ∃ a h₀, Nonempty (Booked seat C₁ table₀ ν μ encode D₀ costs slack w o₀ t₀
      window origin (path.time j) a (path.time q) (post.map path.time) anchors ξ h₀) ∧
      (S.west h₀).2=input ∧ (S.east h₀).1.y=output ∧ (S.east h₀).1.action=action := by
  obtain ⟨r⟩ := issueAt fee sel seat lane D₀ tune common C₁ anchors input output action size
    table₀ ν μ ξ (fun _ _ _ => encode (Vetting.page F₀ W w o₀ t₀ origin (path.time j) costs))
  have far : W.coord w r.pick.cut≤path.time q := by
    have a := r.pick.winner.assessed.site
    have b := Nat.le_trans a.above a.visible.after
    change GSH.Sites.front s _ _ ≤ (F₀.line t₀).next (path.time j) at b
    have := plenty sel p₀ (by have := fee.large;omega)
    unfold GSH.Sites.front at b
    omega
  have job := r.pick.funds.job
  have sent := r.pick.sent.command
  have east : S.east r.pick.tag=Dispatch.last r.pick.job.call :=
    congrArg Dispatch.last sent
  have west : S.west r.pick.tag=Dispatch.first r.pick.job.call :=
    congrArg Dispatch.first sent
  have angle : (S.east r.pick.tag).2=r.pick.turn := by rw [east];exact job.angle
  have recd := from_plan (F₀.actual t₀ p₀) (F:=F₀) (t:=t₀) rfl r.pick.funds.place r.pick.member job far
  refine ⟨r.pick.cut,r.pick.tag,⟨⟨p₀,r.pick.slot,r.pick.target,r.pick.job,r.pick.miss,
    r.pick.Q,r.pick.j₀,?_,job.orders,r.pick.sent,carries r rfl,?_,path.live _ sel.live,
    sel.selected.band,r.idle⟩⟩,?_,?_,?_⟩
  · rw [angle];exact r.pick.winner
  · rw [east];exact recd
  · rw [west];exact job.input
  · rw [east];exact job.output
  · rw [east];exact job.carries

end
end GSH.Bridging
