module

public import GSH.Bridging.Compare
public import GSH.Mixed.Geom.SmoothTrans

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


open Bidding
namespace Booked
variable (bid₀ : Booked seat C₁ table₀ ν μ₁ encode D₀ costs slack w o₀ t₀
    window origin i a q post anchors ξ h₀)

theorem resulting (fin : F₀.Final) (room : seamSpace s g C)
    (sp : Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ) (turn : Bool) :
    Assessed F₀ seat.pins w' o' u' i (a-Trial.reach g) a b' (b'+Trial.reach g)
      (Dispatch.bit s turn) :=
  ⟨sp.assessed.valid,sp.assessed.high,Dispatch.allowed turn s,
    sp.assessed.high.arrival fin room sp.east (Dispatch.allowed turn s),
    sp.assessed.guard,sp.assessed.far⟩

include bid₀

theorem departure (fin : F₀.Final)
    (sp : Spliced F₀ seat.pins w w' o' t₀ u' i a b' θ) :
    sender F₀ (B:=γ) D₀.coarse (W.westTape (w'.take a) a T o') i costs := by
  have seen := WestReading.of_final fin bid₀.valid sp.assessed.valid sp.west.past
    ⟨bid₀.winner.assessed.high.live,bid₀.winner.assessed.high.site⟩
  have ref : WestReading F₀ t₀ t₀ i :=
    ⟨Smooth.reflexive _ sp.west.past.lengths.1,fun _ _ => rfl⟩
  have tests := (ref.fields bid₀.winner.assessed.axis (cut:=W.coord w a)
    (fun _ _ _ => Iff.rfl)).mp bid₀.winner.clear.sender
  rw [sp.west.coord] at tests
  apply (sender_actual fin sp.assessed.high sp.assessed.guard sp.assessed.far sp.assessed.axis).mp
  apply (seen.symm.fields sp.assessed.axis (cut:=W.coord w' b') ?_).mpr tests
  apply ray_of_words γ
  intro z hz
  have pos : 0<W.coord w' b' := by
    have far := sp.west.far
    have p := Nat.mul_pos (show 0<W.τ₀+400 by omega) W.small.1
    unfold seamMargin at far
    omega
  have step := (sp.west.word (max z 0) (by omega) (by omega)).symm
  unfold High.line at *
  rwa [show (max z 0).toNat=z.toNat by omega] at step

end Booked


end
end GSH.Bridging
