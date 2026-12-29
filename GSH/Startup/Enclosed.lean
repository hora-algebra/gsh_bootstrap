module

public import GSH.Startup.Proximity

@[expose] public section

/-! Long observations uniquely come from a stored interval.
The bound uses the literal right strip for an unshifted origin,
or the actual through-going run for a deep one. -/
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
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {h : High.Line A} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem at_probe : (i:Int)+probe F B t i=(F.chart t).scalar i+B.reach :=
  a₁.fits.position t i

theorem location (size : B.reach+S.F.N≤π.d) : probe F B t i≤g.d := by
  have := (a₁.fits.digit t i).2
  have := a₁.at_probe
  have := scalar F t i
  have := a₁.fits.scale
  omega

theorem enclosed (short : L≤80*g.base)
    (cover : U.Covers (i+probe F B t i) r q f)
    (long : i+probe F B t i+20*g.d<r) :
    (reply F B t i r c).informed=true := by
  have e := a₁.atSite
  have := cover.left
  have := cover.right
  have := U.geometry
  have := g.positive
  have := a₁.at_probe
  have := a₁.fits.reach
  have bound : ((F.chart t).scalar i:Int)≤U.nominalStart+2*s.δ :=
    Panel.start_bound (A:=F.actual t e.1) (B:=U) e.2.1.2 e.2.1.1
      (show (F.chart t).scalar i≤U.stop+10*g.d by omega)
  have si : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  have := cover.right_break (by omega) a₁.hit.run.broken
  have q₀ : U.frame.q.val=q := by rw [Panel.frame,U.ok.frame_q,cover.period]
  rw [a₁.known,index,Reading,
    Intervals.interval (U:=U) short q₀ (by unfold Intervals.zone;omega) cover.left
      cover.right (by omega) long]
  simp

theorem stored (short : L≤80*g.base)
    (c₀ : Criterion U s ((F.chart t).scalar i) B.reach.toNat r q f) :
    (reply F B t i r c).informed=true := by
  have := a₁.fits.reach
  have := a₁.at_probe
  have cover := c₀.cover
  have room := c₀.room
  rw [show (F.chart t).scalar i+B.reach.toNat=i+probe F B t i by omega] at cover room
  exact a₁.enclosed short cover room

theorem after (lit : LitSuffix T W w b o t)
    (short : L≤80*g.base) (size : B.reach+S.F.N≤π.d)
    (enough : 4*(W.pre:Int)+B.reach≤π.Z)
    (low : i≤W.coord w b) (hi : W.coord w b≤i+probe F B t i)
    (long : π.Z<span F t i r) :
    (reply F B t i r c).informed=true := by
  have := a₁.at_probe
  have := a₁.location size
  have := W.wide
  unfold span at long
  obtain ⟨U,_,cover⟩ := Boundary.covered lit a₁.hit.run.run hi (by omega) (by omega)
  exact a₁.enclosed short cover (by omega)

end Finding

end
end GSH.Startup
