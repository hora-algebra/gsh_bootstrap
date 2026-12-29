module

public import GSH.Rightward.Ordinary

@[expose] public section

/-! The shield at an unshifted extra right uses the angular grid
near the present cut and near the first break. -/
set_option autoImplicit false
namespace GSH.Rightward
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
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {len x₁' x₂' z₁' z₂' : Int}

namespace Window
variable (h : Window F B t u j j')
include h

theorem watch (seen : Circuit.Receiver S (F.grid t) j h₀ y)
    (short : ω≤j+(shelter g:Int)) :
    B.watch (history S (F.grid t) j) (ω-j) y =
      B.watch (history S (F.grid u) j') (ω-j) y := by
  have := S.F.right seen.1;have := B.high
  have := B.wide;have := h.fit.reach;have := h.fit.short;have := h.fit.scale
  have := ample h.fit
  have fixed := h.chart (x:=y+B.reach) (by omega) (by omega)
  have moved : ∀ d, B.tight (ω-j) d →
      B.delta (history S (F.grid t) j) y d=B.delta (history S (F.grid u) j') y d := by
    intro d yes
    have := yes.2.2;have := Int.mul_nonneg (Int.le_of_lt yes.1) (Int.le_of_lt B.base.sp)
    unfold delta
    rw [fixed,h.chart (x:=y+B.reach+d*B.step) (by omega) (by omega)]
  funext i
  apply propext
  exact ⟨fun ⟨d,m,e⟩ => ⟨d,m,(moved d m).symm.trans e⟩,
    fun ⟨d,m,e⟩ => ⟨d,m,(moved d m).trans e⟩⟩

theorem covered (seen : Circuit.Receiver S (F.grid t) j h₀ y)
    (long : j+2*π.d≤ω) (short : ω≤j+(shelter g:Int)) (pos : ω+j'=z₁+j)
    (a : B.Covered (line R.letter (letters t)) (F.grid t) ρ f ω j y h₀) :
    B.Covered (line R.letter (letters u)) (F.grid u) ρ (shift f ((j:Int)-j')) z₁ j' y h₀ := by
  refine ⟨by rw [show z₁-j'=ω-j by omega];exact a.colors,
    h.inspection long short pos a.inspect,a.small.shifted _,?_⟩
  rw [shield,show z₁-j'=ω-j by omega,←h.watch seen short,a.small.same,a.small.move,
    show (j:Int)-j'+j'=j by omega]
  exact a.clear

theorem full (limit : Limited T R B t j)
    (a : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      j (10*B.Ys) ρ f ω) (pos : ω+j'=z₁+j) :
    Circuit.Sight (line R.letter (letters u)) (plainAt T R u)
      j' (10*B.Ys) ρ (shift f ((j:Int)-j')) z₁ := by
  have := B.wide;have := ρ.pos;have := ρ.size
  exact h.sight limit (by omega) (by omega) (by omega) a (by omega) pos

theorem backup (limit : Limited T R B t j) (seen : Circuit.Receiver S (F.grid t) j h₀ y)
    (a : ShortView F B t j h₀ y ρ f ω) (pos : ω+j'=z₁+j) :
    ShortView F B u j' h₀ y ρ (shift f ((j:Int)-j')) z₁ := by
  have := B.wide;have := ρ.pos;have := ρ.size;have := a.sight.long
  have short := limit (by omega) (by omega) (by omega) a.sight
  refine ⟨h.full limit a.sight pos,h.covered seen (by omega) short pos a.real,?_⟩
  change (own C₀ h₀).atPhase (a.real.small.shifted _).typeOf ((a.real.small.shifted _).phase j')
  rw [a.real.small.same,a.real.small.move,show (j:Int)-j'+j'=j by omega]
  exact a.phase

end Window
end
end GSH.Rightward
