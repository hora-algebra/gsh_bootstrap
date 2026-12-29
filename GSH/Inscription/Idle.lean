module

public import GSH.Inscription.Uniform

@[expose] public section

set_option autoImplicit false
namespace GSH.Delivery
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


def Idle (N : CountClock.Machine π I Z c₀) (W : Control R)
    (w : Word A) (a : Nat) : Prop :=
  NoPrefix W w a ∨ ∃ (F : Run A) (tgt : N.Receiver), F.Yes R w 0 ∧ F.lo≤a ∧
    a+2*g.d≤F.hi ∧ tgt.valid ∧ tgt.slot=none ∧ tgt.age=F.rightAge R a

namespace Idle
variable (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (flight : Geom.Flight seat.pins w s origin a)
include lane flight

theorem stationary (land : Landing F₀ B W w t₀ origin i y ρ f j G)
    (hit : Rejoin.Backup B bit₀
      (High.line R.letter (Tape.letters t₀)) (plainAt T R t₀) screen ρ f
      i z₀ j (basePoint R G origin i) (G.count R) k₀ role name display slot (W.coord w a)) :
    Idle N W w a := by
  obtain ⟨_,_,_,_,_,far,_,_,_,start,sight,_,short⟩ := hit
  have pos : (W.coord w a:Int)+origin=i+(a:Int) := by
    have := lane.position flight
    omega
  have lo := land.start
  have hi := land.near
  have := sight.long
  have := B.wide
  have := seat.fits.scale
  have span := nearSpan.of_left far.west.1
  rw [Int.toNat_natCast] at span
  unfold nearSpan at span
  have := seat.fits.width
  have := lane.size_bound
  refine .inr ⟨G,?_⟩
  have left : G.lo≤a := by omega
  have last := land.trace.front pos (by omega)
  rw [(land.ages pos).2] at short
  rcases short with ok|ok
  · exact ⟨.short _,land.trace.run,left,last,ok,rfl,CountClock.Machine.Receiver.literal ..⟩
  exact ⟨.extra _,land.trace.run,left,last,ok,rfl,CountClock.Machine.Receiver.other ..⟩

theorem normal
    (hit : B.Away cmd name (High.line R.letter (Tape.letters t₀)) (plainAt T R t₀)
      (aliveAt t₀) screen i z₀ family display slot (W.coord w a)) :
    Idle N W w a := by
  obtain ⟨_,_,_,real,_⟩ := hit.1
  have span := nearSpan.of_left real.2.2.2.2.2.1.1
  rw [Int.toNat_natCast] at span
  have := seat.fits.width
  have := lane.size_bound
  have := lane.position flight
  have := flight.margin
  unfold nearSpan at span
  have short : a≤origin+100*s.R := by omega
  exact .inl (lane.no_prefix (by omega) short (seat.no_prefix hit.2 (by omega)))

end Idle

end
end GSH.Delivery
