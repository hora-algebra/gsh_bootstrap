module

public import GSH.Mixed.Geom.Approved

@[expose] public section

/-! A chosen high sender in a genuine offered corridor can
be fulfilled by one physical high slot. The two alternative
families retain all unilateral hidden-label choices. -/
set_option autoImplicit false
namespace GSH.Startup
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


namespace Allowance
variable (fee : Allowance B W s costs slack)
    (sel : Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post)
include fee sel

variable (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j))
include seat lane


theorem fulfill
    (clear : cmd.mark=none)
    (clock : Dispatch.Clock D lamp₀) (tune : Pilot.Tune P lamp₀)
    (common : Pilot.Common lamp₀ π.d K.τ B.num)
    (kit : Wiring.Harness C₀ π) (anchors : Dispatch.Lists p)
    (input output : V) (action : HAction p M V)
    (grid : Grid) (sample : Option (Terminal.Survey A)) :
    ∃ family : High.Family K.n,
      Granted seat w o₀ window origin t₀ p₀ path costs slack j q post anchors
        (fun _ => False) (nearSpan S (path.time j)) input output action clock γ.m
        (fun name => B.Away cmd name (line R.letter (letters t₀)) (plainAt T R t₀)
          (aliveAt t₀) grid (path.time j) (F₀.zeta t₀ (path.time j)) family
          (B.display sample (F₀.zeta t₀ (path.time j)))) ∨
      ∃ y ρ f r G, Landing F₀ B W w t₀ origin (path.time j) y ρ f r G ∧
        Approved seat w o₀ window origin t₀ p₀ path costs slack j q post clock kit
          family y ρ f r G := by
  obtain ⟨_,_,job,res⟩ := fee.near sel (p₀:=p₀) clock anchors
    (fun _ => False) input output action
  have high := res.high lane seat.fits ⟨Nat.le_refl _,Nat.le_add_right ..⟩
  obtain ⟨fam,spare|⟨y,ρ,f,r,G,land,stock⟩⟩ :=
    seat.availabilityBit fee.localFit lane high clear clock tune common kit job grid sample
  · refine ⟨fam,.inl ?_⟩
    apply res.grant lane spare (Int.le_of_lt γ.pos)
    exact fun _ _ hit => seat.away_ready lane fee.margin hit
  exact ⟨fam,.inr ⟨y,ρ,f,r,G,land,fee.approve sel seat lane land stock⟩⟩

end Allowance
end
end GSH.Startup
