module

public import GSH.Mixed.Geom.SeatSpans

@[expose] public section

/-! Apply the angular separation and screening tests on the
literal high window. The pitch is fixed by the count scale. -/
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

namespace Seated
variable (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
include seat lane


theorem deliver
    (place : Places (F₀.actual t₀ p₀) i slack span₀ turn target)
    (offer : Bidding.Offered F₀ t₀ miss i target costs turn J₀ anchors D₀)
    (spares : Nonempty (D₀.Spares J₀.requests (line R.letter (letters t₀)) s.δ π.d j₀ Q))
    (start : 0≤j₀)
    (each : ∀ l e, Q l e → Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin miss span₀ e) :
    ∃ l c, Bidding.WinningFlight F₀ seat.pins w o₀ t₀ p₀ i window origin
      target costs turn J₀ (Bidding.queried anchors F₀ t₀ miss i target costs)
      D₀ Q j₀ l c ∧ span₀ (W.coord w c) := by
  rw [seat.fits.scale] at spares
  obtain ⟨S₀⟩ := spares
  obtain ⟨l,c,_,winner⟩ := (Bidding.winner (fallback:=False) lane place offer S₀ seat.lamp start
    (fun l h _ => .inl (each l _ h))).resolve_right id
  obtain ⟨c',u,eq,yes,_⟩ := each l _ winner.taken
  have pos := lane.position winner.flight
  have : c'=c := by omega
  exact ⟨l,c,winner,this ▸ yes⟩

theorem away_ready (pad : (seamMargin W:Int)≤10000*P.pad)
    (hit : B.Away cmd name (line R.letter (letters t₀)) (plainAt T R t₀)
      (aliveAt t₀) screen i z₀ family display slot e) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin (fun _ => False) (nearSpan S i) e := by
  apply seat.away lane pad hit
  obtain ⟨_,_,_,real,_⟩ := hit.1
  exact nearSpan.of_left real.2.2.2.2.2.1.1

theorem backup_ready (pad : (seamMargin W:Int)≤10000*P.pad)
    (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (small : ρ.q≤γ.Q)
    (hit : Rejoin.Backup B bit₀ (line R.letter (letters t₀)) (plainAt T R t₀) screen ρ f
      i z₀ r (basePoint R G origin i) (G.count R) k₀ role name display slot e) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin
      (Bidding.unresolved W w o₀ T t₀ (fun v => v.hi<origin)
        (fun v => origin<v.lo ∧ v≠G)) (nearSpan S i) e := by
  apply seat.standby lane pad land small (backup_forget hit)
  obtain ⟨_,_,_,_,_,far,_⟩ := hit
  exact nearSpan.of_left far.west.1

theorem lifted_ready (big : 100*(s.R:Int)≤B.Ys)
    (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (hit : B.Lifted C₁ (line R.letter (letters t₀)) (plainAt T R t₀)
      ρ f i z₀ r (basePoint R G origin i) (G.count R) name display assign slot e) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin
      (Bidding.unresolved W w o₀ T t₀ (fun v => v.Before G)
        (fun v => G.Before v)) (deepSpan s y r) e :=
  seat.lifted lane land hit (land.hit big hit)

end Seated
end
end GSH.Startup
