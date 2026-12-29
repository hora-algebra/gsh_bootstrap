module

public import GSH.Across.Last

@[expose] public section

/-! Reconstruction of the unique actual support associated with
a positive onset and a long common continuation. -/
set_option autoImplicit false
namespace GSH.Across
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat} {seat : Seated W F B}


structure WithPanel (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (i j : Nat) (ρ : Pitch π) (r q : Nat)
    (f : High.Line A) (c : Sample A M Y s g)
    (h₀ : S.tag) (β e α ℓ₀ : Int) (a₂ : H) (v₀ : N.Arm)
    (w : Word A) (o : Run A → Prior → Y) (P₀ : Pins W)
    (a b : Nat) (U : Panel W w T t) : Prop
    extends View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ where
  cut : W.coord w b=j
  deep : 10*B.Ys≤(r:Int)-j
  exactStart : ℓ₀+a=j+(U.run.start R:Int)
  over : Occupies P₀ o U a b
  track : LaneTrace R w b j 0 r q f U.run
  hit : Criterion U s ((F.chart t).scalar i) B.reach.toNat r q f

theorem withPanel (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
    (size : Stage F B W)
    (lit : LitSuffix T W w b o t)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (west : P₀.lamp.clean (line R.letter w) a)
    (shifted : Shifted P₀ w a G₀)
    (cut : W.coord w b=j)
    (start : ℓ₀+a=j+(G₀.start R:Int))
    (onset : (G₀.lo:Int)+j≤i+(a:Int)+Periods.cutoff S)
    (deep : 10*B.Ys≤(r:Int)-j) :
    ∃ U, WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U := by
  have long := h.toShift.far size
  have := size.scale;have := B.wide;have := B.size
  have := Periods.limits S
  have := size.interval;have := size.reach
  have := h.found.at_probe
  have before : i+probe F B t i≤W.coord w b := by omega
  have reach := shorter lit h.found.hit.run.run (by omega)
  have probe : FirstBreak T R (F.actual t ha).text
      ((F.actual t ha).ruler.scalar i+B.reach.toNat) r q f := h.found.asProbe
  have eq : (F.actual t ha).ruler.scalar i=(F.chart t).scalar i := rfl
  obtain ⟨U,act,same,cross,crit,_⟩ := (extend high.high lit).deep high.text shifted west
    high.after high.room high.site high.live probe (by omega) (by omega) (by omega) reach
  subst G₀
  refine ⟨U,h,cut,deep,start,occupies high act shifted cross,?_,crit⟩
  rw [←cut]
  exact trace lit cross shifted h.found.hit.run before (by omega) crit.cover.period crit.cover.phase

end
end GSH.Across
