module

public import GSH.Inscription.Idle
public import GSH.Mixed.Geom.ReviewHigh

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


namespace Idle
variable {pin : Pins W}

theorem move (offer : Idle N W w a)
    (seen : Review R w w' a b' g.G) (right : RightTest pin w a) :
    Idle N W w' b' := by
  have := W.margins
  have space : 1502*g.base*g.d≤g.G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g.room
  have small : 40*W.C*g.d≤g.G :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) space
  rcases offer with no|⟨F,tgt,yes,before,after,valid,miss,age⟩
  · exact Or.inl (seen.empty small no)
  have under : F.hi<a+g.G := by
    cases right.shape with
    | ordinary no =>
      have := no.excludes yes before
      have := Nat.mul_le_mul_left (40*W.C) yes.small
      omega
    | @extra H lit start endAt early _ =>
      have eq := lit.unique yes (by omega)
      subst H
      have := Nat.mul_le_mul_left (1502*g.base) yes.small
      omega
  obtain ⟨H,rim,good,start⟩ := seen.rim yes before (by omega) under
  have := rim.right
  have eq := rim.age pin.covariant yes (by have := yes.offset;have := yes.small;omega)
    good (by have := good.offset;have := good.small;omega)
  exact Or.inr ⟨H,tgt,good,start,by omega,valid,miss,age.trans eq⟩

theorem splice {rawTail : Word A} {H₀ : Trial.Cut A}
    (offer : Idle N W H₀.word H₀.b)
    (band : Trial.Band pin H₀) (east : Trial.East R H₀ rawTail)
    (same : Slide R w (H₀.apply rawTail) b' H₀.b) :
    Idle N W w b' := by
  have read := east.before.review (Nat.zero_le _) band.ahead
  exact offer.move (read.join (same.symm.review read.later)) band.right

end Idle

end
end GSH.Delivery
