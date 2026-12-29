module

public import GSH.Mixed.Geom.Landing

@[expose] public section

/-! Exact origin, right count and nominal aligned entry of
a genuine on-lane phase. -/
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


namespace Landing
variable (h : Landing F B W w t origin i y ρ f r G)
include h

theorem aligned (seat : Seated W F B) : γ.enters ρ.q f (basePoint R G origin i) := by
  have e := seat.pins.aligned h.trace.run (G.aligned_start R)
  rw [seat.lamp,Orbit.Lamp.enters,h.pitch,h.trace.phase,
    γ.base_shift h.spell.least] at e
  rw [Orbit.Lamp.enters,basePoint,show (G.start R:Int)+i-origin=G.start R+(i-origin:Int) by
      omega,Int.add_emod,e,←Int.add_emod,Int.sub_add_cancel]
  exact Int.emod_emod ..

theorem nominal :
    Digit ρ.q ((r:Int)-basePoint R G origin i-ρ.q*G.count R) := by
  have := h.enough.inner (Nat.zero_lt_succ _)
  have := h.trace.last
  unfold Run.stop Run.pos at *
  rw [←h.pitch,Int.mul_comm,←Int.natCast_mul]
  unfold Digit basePoint
  omega

theorem harbor (seat : Seated W F B) (lane : InLane (F.actual t proof) W w o window origin i) :
    B.Harbor (line R.letter (letters t)) (plainAt T R t) i
      ρ f y r (basePoint R G origin i) (G.count R) := by
  obtain ⟨early,near,short,_⟩ := h.bounds lane
  have := h.start
  have := h.trace.run.offset
  have := h.trace.run.small
  have := h.pitch
  have := seat.earlyLeft
  have := seat.fits.scale
  have := lane.width
  have := W.wide
  refine ⟨h.spell,⟨h.early,h.near⟩,by unfold basePoint;omega,
    by unfold basePoint;omega,h.nominal,?_,fun _ => h.aligned seat⟩
  rw [seat.top] at short
  omega

theorem ages (atCut : e+origin=(i:Int)+a) :
    Circuit.age ρ (basePoint R G origin i) e=G.leftAge R a ∧
    Circuit.rem ρ (basePoint R G origin i) (G.count R) e=G.rightAge R a := by
  have eq : Circuit.age ρ (basePoint R G origin i) e=G.leftAge R a := by
    rw [Circuit.age,Run.leftAge,h.pitch,basePoint,
      show e-((G.start R:Int)+i-origin)=a-(G.start R:Int) by omega]
  have := h.trace.run.split a
  exact ⟨eq,by rw [Circuit.rem,eq];omega⟩

theorem right_age (seat : Seated W F B) (start : i≤e) :
    Circuit.rem ρ (basePoint R G origin i) (G.count R) e=
      directedAge R ρ.q.toNat (shift f r) r e := by
  have loc := local_eq origin start
  have := h.trace.run.offset
  have := h.trace.run.small
  have := h.wide
  exact (h.ages loc).2.trans (h.trace.age seat.pins.covariant (by omega) loc)

end Landing
end
end GSH.Startup
