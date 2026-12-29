module

public import GSH.Inscription.Calm
public import GSH.Bridging.Select

@[expose] public section

/-! The positive and the static receipt read on the actual extension
of the right factor. The supplied field of the lower tag is conditional
on activity and does not change the physical high tests. -/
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

structure Donor (seat : Seated W F₀ B) (C₁ : Wiring.Harness C₀ π)
    (table₀ : Record D M V b Aux → GSH.Intervals.Table s S) (ν : Int)
    (μ₁ : Inscription.Labels C₀ (X × a₀.Point)) (decode : Z → Vetting.Page a₀ b)
    (costs slack : Nat) (w : Word A) (o₀ : Run A → Prior → Record D M V b Aux)
    (t₀ : Program A M V D b Aux g.d) (i a j q : Nat)
    (post : Option Nat) (ξ : X) (h₀ : S.tag) : Prop where
  arm : Encounter F₀ B table₀ ν seat.pins w o₀ a a i j t₀
  sent : ∃ y val, ReceiptAs F₀ B C₁ table₀ ν seat.pins w o₀ a a i j t₀ h₀ y val ∧
    Vetting.Stored F₀ seat.pins w o₀ t₀ i a a costs (decode val)
  ink : Carries μ₁ h₀ ξ i j
  recipient : Recipient F₀ t₀ j q (S.east h₀) post slack
  idle : (S.F.info h₀).1≠.positive → Idle N W w a

theorem Booked.donor {cover : Nat} (r : Booked seat C₁ table₀ ν μ₁ encode D₀ costs slack w o₀ t₀
    window origin i a q post anchors ξ h₀)
    (cfg : Scheme F₀ B W slack)
    (read : ∀ x, decode (encode x)=x)
    (part : Trial.East R r.winner.raw rawTail)
    (sp : Bidding.Spliced F₀ seat.pins w (r.winner.raw.apply rawTail) o' t₀ u' i a a
      (Dispatch.bit s (S.east h₀).2))
    (agree : WestData W w a o₀ o')
    (mem : Bidding.Remembered F₀ t₀ u' i (W.coord w a) (Dispatch.bit s (S.east h₀).2))
    (script : Startup.Script B u' table₀ W o' (r.winner.raw.apply rawTail))
    (room : viewedSpace s g C (extent g B))
    (low : 3000*p.L.H+2000≤cover)
    (long : inwardSpace s g C (cover+100)) :
    Donor seat C₁ table₀ ν μ₁ decode costs slack (r.winner.raw.apply rawTail) o' u'
      i a (W.coord w a) q post ξ h₀ := by
  let val := encode (Vetting.page F₀ W w o₀ t₀ origin i costs)
  obtain ⟨ex,y,tag⟩ := r.stamp.donor val (fun _ _ _ => rfl) cfg seat r.winner part sp mem script room
  refine ⟨ex,⟨y,val,tag,?_⟩,r.ink,r.winner.receive_all mem cfg.fin long r.recipient rfl low,?_⟩
  · unfold val
    rw [read]
    exact storeAll cfg.fin cfg.size r.stamp seat r.winner sp agree
  intro no
  exact (r.idle no).move (part.before.review (Nat.zero_le _) r.winner.arms.ahead)
    r.winner.arms.right


end
end GSH.Bridging
