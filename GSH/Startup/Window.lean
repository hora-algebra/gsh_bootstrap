module

public import GSH.Startup.Status
public import GSH.Correspond.Fast

@[expose] public section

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

namespace Fits
variable (fit : Fits F B)
include fit

theorem valid (t : Tape A M Y g.d) : Valid S.F.N F.P.B (F.grid t) := by
  rw [←fit.grid]
  exact F.P.valid _ _

theorem bare (ok : x≤headAt t) : Survey.bare F t x=Circuit.raw S (F.grid t) x := by
  rw [Survey.bare,ite_eq_left ok,fit.grid]
  rfl

theorem selector (ok : x≤headAt t) :
    Survey.selector F t x=Circuit.piece S (F.grid t) x := by
  rw [Survey.actual F _ ok,fit.grid,fit.δ]
  rfl

theorem see (lo : -(radius s:Int)≤x) (hi : x≤radius s) (ok : (i:Int)+x≤headAt t) :
    (pocket F (radius s) t i).zeta P.D x=Circuit.piece S (F.grid t) (i+x) := by
  rw [Pocket.zeta,pocket_bare F lo hi,←fit.δ]
  exact fit.selector ok

theorem site (ok : i≤headAt t) : (F.zeta t i:Int)=Circuit.piece S (F.grid t) i :=
  (Survey.natural F t ok).symm.trans (fit.selector (Int.ofNat_le.mpr ok))

end Fits

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem head (win : Circuit.window S B.reach x) :
    (reply F B t i r c).head x=Circuit.piece S (F.grid t) (i+F.zeta t i+x) := by
  have h := a₁.fits.digit t i
  have := a₁.fits.width
  have := a₁.fits.reach
  have := a₁.fits.short
  have := a₁.margin
  have := a₁.hit.long
  have := F.space.facts
  have hy : -2*(g.d:Int)≤x ∧ x≤2*g.d := by
    unfold Digit at h
    unfold Circuit.window at win
    omega
  unfold Digit at h
  rw [Int.add_assoc]
  exact a₁.fits.see (by unfold radius;omega) (by unfold radius;omega) (by omega)

theorem vantage (wide : 4*S.F.N+B.reach≤F.P.B) :
    B.Vantage (reply F B t i r c) (F.grid t) F.P.B i (F.zeta t i) := by
  have := a₁.hit.long
  have := a₁.hit.run.last
  exact ⟨a₁.fits.valid _,wide,a₁.fits.reach,a₁.fits.digit _ _,a₁.fits.site (by omega),
    fun _ h => a₁.head h⟩

theorem east (yes : (reply F B t i r c).later=true)
    (lo : -(300*B.Ys)≤x) (hi : x≤300*B.Ys) :
    (reply F B t i r c).east x=Circuit.piece S (F.grid t) (r+x) := by
  change (c.file.suffix.getD _).zeta P.D x=_
  rw [a₁.live yes,Option.getD_some]
  have := a₁.fits.room
  have := a₁.margin
  apply a₁.fits.see (by omega) (by omega)
  unfold radius at *
  omega

theorem bare (yes : (reply F B t i r c).later=true)
    (lo : -2*π.d≤x) (hi : x≤0) :
    (reply F B t i r c).bare x=Circuit.raw S (F.grid t) (r+x) := by
  change (c.file.suffix.getD _).bare x=_
  rw [a₁.live yes,Option.getD_some]
  have := a₁.fits.scale
  have := a₁.hit.run.last
  have := F.space.facts
  rw [pocket_bare F (by unfold radius;omega) (by omega)]
  exact a₁.fits.bare (by omega)

theorem read : Mix.Period.Same (-2*π.d) (4*π.d) (reply F B t i r c).letters
    (Periods.localLine R t r) := by
  intro x lo hi
  change (c.file.literal x).1=_
  rw [a₁.file]
  have := a₁.fits.scale
  have := F.space.facts
  exact pocket_letter F (n:=radius s) (t:=t) (i:=r) (x:=x)
    (by unfold radius;omega) (by unfold radius;omega)

end Finding

end
end GSH.Startup
