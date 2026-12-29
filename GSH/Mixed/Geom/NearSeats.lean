module

public import GSH.Mixed.Geom.FirstDistance

@[expose] public section

/-! The ordinary and standby seats each come with the exact
preconditions of the spatial screening theorem. -/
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


theorem Landing.brief
    (h : Landing F B W w t origin i y ρ f r G)
    (seat : Seated W F B) (start : i≤e)
    (short : Circuit.Brief N (Circuit.rem ρ (basePoint R G origin i) (G.count R) e)) :
    DirectedQuiet W ρ.q.toNat (shift f r) r e := by
  have age := h.right_age seat start
  rcases short with a|b
  · exact seat.directed (dst:=.short _) a rfl
      (age.symm.trans (CountClock.Machine.Receiver.literal _ _).symm)
  exact seat.directed (dst:=.extra _) b rfl
    (age.symm.trans (CountClock.Machine.Receiver.other _ _).symm)

namespace Seated
variable (seat : Seated W F₀ B)
    (lane : InLane (F₀.actual t₀ p₀) W w o₀ window origin i)
    (pad : (seamMargin W:Int)≤10000*P.pad)
include seat pad

theorem near (west : S.F.L tag (e-i)) :
    i+(seamMargin W:Int)≤e ∧ e≤i+100*(s.R:Int) := by
  have l : 10000*P.pad<e-i := S.B.firstDistance west
  have r : 0<e-i ∧ 1000*(e-i)<S.F.N := S.B.leftShort west
  have := seat.fits.width
  have := F₀.space.facts
  omega

include lane

theorem away
    (hit : B.Away cmd name (line R.letter (letters t₀)) (plainAt T R t₀)
      (aliveAt t₀) screen i z₀ family display slot e)
    (inside : span₀ e.toNat) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin (fun _ => False) span₀ e := by
  obtain ⟨tag,_,_,real,_⟩ := hit.1
  obtain ⟨l,r⟩ := seat.near pad real.2.2.2.2.2.1.1
  exact Bidding.present_ordinary lane l r inside (seat.no_prefix hit.2 (by omega))

theorem standby
    (h : Landing F₀ B W w t₀ origin i y ρ f r G)
    (small : ρ.q≤γ.Q)
    (hit : B.Standby (line R.letter (letters t₀)) (plainAt T R t₀) screen ρ f
      i z₀ r (basePoint R G origin i) (G.count R) k₀ role name display slot e)
    (inside : span₀ e.toNat) :
    Bidding.presentAt F₀ seat.pins w o₀ t₀ i origin
      (Bidding.unresolved W w o₀ T t₀ (fun v => v.hi<origin)
        (fun v => origin<v.lo ∧ v≠G)) span₀ e := by
  obtain ⟨tag₀,tag,u₀,veto,call,far,_,_,after,sight,_,brief⟩ := hit
  obtain ⟨l,r⟩ := seat.near pad far.west.1
  have := h.near
  have := h.start
  have := sight.long
  have := B.wide
  have := seat.fits.scale
  apply Bidding.present_extra lane h.trace l (by omega) inside (κ:=0) _
    (h.brief seat (by omega) brief) r (by omega)
  rw [seat.lamp]
  intro big
  have := ρ.pos
  omega

end Seated
end
end GSH.Startup
