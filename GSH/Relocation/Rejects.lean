module

public import GSH.Relocation.Guarded
public import GSH.Mixed.Geom.Assessed
public import GSH.Mixed.Geom.RenewPilot

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

variable {W : Control R} {P₀ : Pins W} {word : Word A}
    {o₀ : Run A → Geom.Prior → Record D M V b Aux} {start west east θ : Nat}
namespace Link
variable (d : Link F₀ t₀ v₀ (Journal.erase log) n m i i' fore aft)
    (yes : Assessed F₀ P₀ word o₀ t₀ i start west east (east+Trial.reach g) θ)
include d yes

set_option maxHeartbeats 950000 in
theorem rejects
    (debt : Unpaid F₀ log r₀ i' (horizon h)) (visit : Attend (F₀.changed log) i')
    (bound : b≤L) (lamp : P₀.lamp=γ) (space : 10*γ.k<s.δ)
    (low : spread h+2202≤fore) (high : spread h+2200≤aft)
    (clip : SamePast t₀ v₀ (W.coord word east+Trial.reach g))
    (band : Trial.EastBand P₀ word east)
    (free : paidOff F₀ (B:=γ) Z₀ P₀ word o₀ t₀ i west east θ h) :
    rejected F₀ (B:=γ) Z₀ log h i' := by
  obtain ⟨x,x',e⟩ := d.strip (k:=spread h+2000) low high
  let j := Bidding.arrivalAt F₀ W word t₀ east θ
  have first := yes.high.endAt
  have start := d.start
  have room : i+s.δ+250*s.R≤j := by
    have far : GSH.Sites.front s (W.coord word east) θ≤j := yes.site.above
    unfold GSH.Sites.front at far
    omega
  let j' := j+m-n
  let cut' := W.coord word east+m-n
  have step : j+m=j'+n := by unfold j';omega
  have next : W.coord word east+m=cut'+n := by unfold cut';omega
  have place : i'≤cut' := by have := d.pos;omega
  have guard := e.guarded debt yes.high.live ⟨yes.site.live,yes.site.at_site⟩
    yes.site.visible.after room step
  have bright : ∃ z, Next (Compass.ray γ R.letter t₀) (W.coord word east) z ∧
      z+γ.k≤((W.coord word east+Trial.reach g:Nat):Int) := by
    have lit := yes.high.high.sunlit yes.high.before yes.high.after yes.high.text
    have size : γ.Q≤(g.d:Int) := by rw [←lamp,←P₀.period];have := W.small;omega
    obtain ⟨u,nx,lo⟩ := lit.marker band.cover yes.high.text size
    have eq := lit.1.fix (east+Trial.reach g) (by omega) (Nat.le_refl _)
    exact ⟨u,nx,by omega⟩
  intro a c own close
  obtain ⟨a₁,c₁,pt⟩ := e.gather yes.axis debt own close guard place
  exact pt.refute (i:=i) (j:=j) (cut:=W.coord word east)
    debt.valid bound visit own close (by have := d.pos;omega) (by omega) (by omega)
    (e.shown_left yes.axis step) (fun _ _ => Beam.send d.past clip next bright) free space

end Link

end
end GSH.Relocation
