module

public import GSH.Later.Input
public import GSH.Mixed.Geom.Criterion
public import GSH.Mixed.Geom.RawOrder
public import GSH.Mixed.Geom.AlignedStrip
public import GSH.Mixed.Geom.TwinPanel

@[expose] public section

/-! A long periodic piece meeting a later genuine site cannot start
on or before the earlier splice. The same exclusion will apply to
a predecessor responsible for a nonzero initial trim. -/

set_option autoImplicit false
namespace GSH.Follow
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
open GSH.Survey GSH.Startup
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
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}

theorem started (act : U.Actual o) (early : U.run.lo≤a) :
    U.start≤W.coord w a+4*g.d := by
  have c := act.coords.1
  have := U.ok.run.offset
  have := U.ok.run.small
  have := U.enter
  have := U.frame.startTrim.isLt
  rcases Nat.le_total U.first a with h|h <;> have := W.coord_mono w h <;> omega

theorem strict (ok : WellFormed L t) (act : U.Actual o)
    (site : (F.line t).site i) (live : i<F.stop t)
    (late : W.coord w a+s.δ+200*s.R≤i) (reach : i≤U.stop+10*g.d) :
    a<U.run.lo := by
  apply Nat.lt_of_not_ge
  intro early
  have := started act early
  have := F.space.facts
  have := F.space.large
  let a₁ := F.actual t ok
  have e : GSH.Sites.Low s a₁.observed (U.start+1) U.stop := U.interior.low F.space.align
  exact a₁.vacant e (by omega) (by omega) live site

end
end GSH.Follow
