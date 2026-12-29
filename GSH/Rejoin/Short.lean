module

public import GSH.Rejoin.Flag

@[expose] public section

/-! Detection on a short standby arm. -/
set_option autoImplicit false
namespace GSH.Rejoin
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


open PowerTrials
variable {role : Physical.Role K.n} {display : Int → Prop}


open Necklaces

structure ShortView (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (j : Nat) (h₀ : S.tag) (y : Int) (ρ : CountClock.Pitch π) (f : High.Line A)
    (x : Int) : Prop where
  sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) ρ f x
  real : B.Covered (line R.letter (letters t)) (F.grid t) ρ f x j y h₀
  phase : (own C₀ h₀).atPhase real.small.typeOf (real.small.phase j)

theorem locate (size : Stage F B W) (a₁ : Finding F B t i r q f c)
    (a₂ : Facing F B t i j h₀ β y 0)
    (sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      j (10*B.Ys) ρ f' x) :
    a₁.tone=ρ ∧ f=f' ∧ (r:Int)=x := by
  apply a₁.look.identity sight
  have := a₂.width;have := a₂.point
  have := a₁.location size.interval
  have := a₁.at_probe
  have := Startup.scalar F t i
  have := size.lag
  have := size.scale
  have := a₁.look.long
  have := sight.long
  have := ρ.size;have := a₁.tone.size
  have := B.wide;have := B.size
  omega

theorem ShortView.matching (size : Stage F B W) (a₁ : Finding F B t i r q f c)
    (a₂ : Facing F B t i j h₀ β y 0)
    (v : ShortView F B t j h₀ y ρ f' x) :
    ShortView F B t j h₀ y a₁.tone f r := by
  obtain ⟨rfl,rfl,rfl⟩ := locate size a₁ a₂ v.sight
  exact v

theorem ShortView.run (a₁ : Finding F B t i r q f c)
    (v : ShortView F B t j h₀ y a₁.tone f r) :
    CleanRun T R t j r q f := by
  have := B.wide;have := B.size
  have sm := a₁.hit.run.run.small
  have := a₁.fits.scale
  exact (Startup.reading v.sight rfl sm (by omega)).run

theorem unmarked (l : Plain F S t i j) : (observed T R t j).2=none := by
  apply l.free _ l.start
  have := S.F.toFrame.positive
  unfold apron
  omega

theorem firstLetter (l : Tail T R t u j j') :
    line R.letter (letters t) j=line R.letter (letters u) j' := by
  simpa only [fromGap,shift,Int.add_zero] using l.words 0 (by decide)

end
end GSH.Rejoin
