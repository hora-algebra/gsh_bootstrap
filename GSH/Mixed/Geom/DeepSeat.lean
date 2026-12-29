module

public import GSH.Mixed.Geom.DeepFlight

@[expose] public section

/-! A concrete moving seat provides all directed-age and
one-sided hypotheses, including the signed short-opponent
test for its intended right age. -/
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


variable {α shift₀ v₀ : Int} {h₀ : H} {l₁ r₁ : N.Arm}

namespace Landing
variable (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (seat : Seated W F₀ B)
    (move : B.Movement C₁ ρ f i z₀ (basePoint R G origin i) r
      (G.count R) name assign tag v₀ (e-i) α shift₀ h₀ l₁ r₁)
include land seat move

theorem lifted_count :
    i≤e ∧ e+2*(g.d:Int)≤r ∧
    8*(W.C:Int)≤G.leftAge R (localCut origin i e) ∧
    G.leftAge R (localCut origin i e)<2*(g.base:Int) := by
  obtain ⟨_,offer⟩ := move.supplied
  have := move.far
  have := B.wide
  have := seat.fits.scale
  have first : i≤e := by omega
  have age := move.starts
  rw [show i+(e-i:Int)=e by omega,(land.ages (local_eq origin first)).1] at age
  rw [age,←seat.count,seat.raw.base]
  exact ⟨first,by omega,offer.offer.start⟩

theorem lifted_quiet :
    DirectedQuiet W ρ.q.toNat (shift f r) r e := by
  have valid : (CountClock.Machine.Receiver.long (M:=N) r₁).valid := move.target.valid
  have no : (CountClock.Machine.Receiver.long (M:=N) r₁).inc=none := by
    rw [CountClock.Machine.Receiver.inc,move.target.name]
    rfl
  have age := move.finishes
  rw [show i+(e-i:Int)=e by omega,land.right_age seat
    (land.lifted_count seat move).1] at age
  exact seat.directed valid no age

end Landing


theorem Seated.lifted (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (land : Landing F₀ B W w t₀ origin i y ρ f r G)
    (hit : B.Lifted C₁ (line R.letter (letters t₀)) (plainAt T R t₀)
      ρ f i z₀ r (basePoint R G origin i) (G.count R) name display assign slot e)
    (inside : span₀ e.toNat) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin
      (Bidding.unresolved W w o₀ T t₀ (fun v => v.Before G)
        (fun v => G.Before v)) span₀ e := by
  obtain ⟨u₁,tag,v₁,y₁,κ,α,e₀,h₀,l₁,r₁,veto,_,_,allowed,move,_⟩ := hit
  obtain ⟨first,last,small,large⟩ := land.lifted_count seat move
  have loc := local_eq origin first
  have hi := land.trace.front loc last
  have lit := land.trace.run
  have legal : seat.pins.Legal G (localCut origin i e) := by
    apply land.trace.legal loc κ
    rw [seat.lamp,Int.toNat_of_nonneg (Int.le_of_lt ρ.pos)]
    exact allowed
  have low := (lit.advanced small large).1
  have quiet := land.trace.quiet seat.pins.covariant (by omega) hi loc (land.lifted_quiet seat move)
  have := (land.bounds lane).2.1
  have := F₀.space.facts
  obtain ⟨flight,actual⟩ := lane.climb lit (by omega) (by omega) hi small large legal quiet
  exact Bidding.projected lane flight loc inside
    (fun _ high => Bidding.fixed_stretch high actual)

end
end GSH.Startup
