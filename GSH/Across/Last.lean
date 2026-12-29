module

public import GSH.Departing.Direct
public import GSH.Mixed.Geom.DeepMemory

@[expose] public section

/-! A sufficiently long common phase determines the right
endpoint exactly, even when copies have been erased. -/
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


theorem last (lit : LitSuffix T W w b o t) (cross : Straddle U a b)
    (active : Shifted P₀ w a U.run)
    (no : observed T R t r≠(f r,none)) (early : W.coord w b<r)
    (phase : f=atGap U.run b (W.coord w b)) : U.last≤r := by
  have := cross.last
  have := cross.before
  have := cross.length
  have := lit.bank.stop U.run active.support (by omega)
  have := allowances g
  apply Nat.le_of_not_gt
  intro ahead
  let k := r-W.coord w b
  have atK : 0<k ∧ k+4*g.d≤shelter g ∧ r=W.coord w b+k ∧
      U.run.lo≤b+k ∧ b+k<U.run.hi := by unfold k;omega
  obtain ⟨lo,hi,eq,left,right⟩ := atK
  apply no
  rw [eq,lit.read lo hi,active.support.support.letters (b+k:Nat) (by omega) (by omega),phase]
  unfold atGap shift
  congr 2
  omega

theorem trace (lit : LitSuffix T W w b o t) (cross : Straddle U a b)
    (active : Shifted P₀ w a U.run)
    (clean : Periods.Broken T R t x₀ r q f)
    (past : x₀≤W.coord w b) (early : W.coord w b<r)
    (pitch : U.run.q=q) (phase : U.phase=f) :
    LaneTrace R w b (W.coord w b) 0 r q f U.run := by
  have eq : f=atGap U.run a (W.coord w b) := phase.symm.trans cross.offset
  have eq' := eq.trans cross.target
  have reach := shorter lit clean.run (by omega)
  have up := cross.follows lit.text lit.light.1
    (by rw [←eq,pitch];exact clean.run) past reach
  have down := last lit cross active clean.broken early eq'
  have := cross.before;have := cross.length;have := cross.last
  have := active.past;have := active.live;have := active.support.offset
  refine ⟨Run.support_size active.support.support (by omega),by omega,by omega,pitch,?_⟩
  rw [eq',atGap,Orbit.trans]
  funext x
  unfold shift
  congr 1
  omega

end
end GSH.Across
