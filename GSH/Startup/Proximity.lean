module

public import GSH.Startup.Inspect
public import GSH.Boundary.Length
public import GSH.CountGate.Views

@[expose] public section

/-! On a short observation the two branches needing a genuine
interval both fail, regardless of whether an interval was saved. -/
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

theorem nonneg : B.reach≤span F t i r := by
  have := a₁.hit.long
  have : (i:Int)+probe F B t i=(F.chart t).scalar i+B.reach := a₁.fits.position t i
  unfold span
  omega

theorem quiet (short : span F t i r≤π.Z) (z : Int) (ι : Type) :
    Terminal.informed C₀ N ι z (some (reply F B t i r c))=none := by
  apply Terminal.vacant C₀ (a₁.timed (ρ:=a₁.tone) rfl)
  apply N.absent
  rw [scalar]
  have := a₁.nonneg
  have := a₁.fits.reach
  unfold span at *
  omega

theorem no_trigger (short : span F t i r≤π.Z) (t₀ : S.tag) :
    ¬N.trigger (((reply F B t i r c).span-B.reach)/(reply F B t i r c).q) t₀ := by
  have eq := (a₁.timed (ρ:=a₁.tone) rfl).1
  rw [eq]
  change ¬N.trigger ((span F t i r-B.reach)/a₁.tone.q) t₀
  have p := a₁.tone.pos
  have n₀ := a₁.nonneg
  have := a₁.fits.reach
  have l := Int.ediv_nonneg (show 0≤span F t i r-B.reach by omega) (Int.le_of_lt p)
  have d := Int.emod_nonneg (span F t i r-B.reach) (Int.ne_of_gt p)
  have h := Int.mul_ediv_add_emod (span F t i r-B.reach) a₁.tone.q
  have m := Int.mul_le_mul_of_nonneg_right (show 1≤a₁.tone.q from p) l
  rw [Int.one_mul] at m
  intro v
  have := CountClock.Machine.trigger_lower v (by omega)
  omega

theorem no_small (short : span F t i r≤π.Z) (t₀ : S.tag) (out : Out p M V) (d z : Int) :
    ¬B.NearHit (reply F B t i r c) z t₀ out d := by
  rintro ⟨_,_,_,_,_,hit,_⟩
  exact a₁.no_trigger short _ hit.trigger

theorem first : FirstBreak T R t (i+probe F B t i) r q f :=
  ⟨a₁.hit.run.run,a₁.hit.run.broken⟩

theorem asProbe : FirstBreak T R t ((F.chart t).scalar i+B.reach.toNat) r q f := by
  have := a₁.fits.reach
  have : (i:Int)+probe F B t i=(F.chart t).scalar i+B.reach := a₁.fits.position t i
  rw [show (F.chart t).scalar i+B.reach.toNat=i+probe F B t i by omega]
  exact a₁.first

end Finding

end
end GSH.Startup
