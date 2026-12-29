module

public import GSH.Positive.Answer

@[expose] public section

/-! The complete suffix fixes both the end relative to the cut
and the phase at that end. No low name equality is used here. -/
set_option autoImplicit false
namespace GSH.Positive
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

namespace Deep
variable (h : Deep F B C₁ t i j r q f c h₀ β y e α ℓ₀ m₀ pad₀ a₂ a₄ v₀ v₂)
include h


theorem place (size : Stage F B W) :
    (F.chart t).scalar i+B.reach.toNat+20*g.d<j := by
  have := size.scale;have := size.short;have := size.reach
  have := h.source.forward
  have := h.head.cut
  have := h.head.width
  have := h.found.at_probe
  have := h.found.location size.interval
  have := size.step;have := B.wide;have := B.size
  have min := Int.mul_le_mul_of_nonneg_right (show 1≤e by omega) (show 0≤B.step by omega)
  rw [Int.one_mul] at min
  omega

theorem sight (size : Stage F B W) :
    Circuit.Sight (line R.letter (letters t)) (plainAt T R t) (j+1:Int)
      (8*B.Ys) h.found.tone f r := by
  have := h.place size;have := size.reach
  have := Startup.scalar F t i
  have := h.deep;have := B.size
  exact h.found.look.atNext (by omega) (by omega)

variable (k₀ : Deep F B C₁ u i' j' r' q' f' c' h₀ β' y e' α' ℓ₁ m₁ pad₁ a₃ a₄ v₁ v₂)
include k₀

theorem same (size : Stage F B W) (meet : Boundary.Suffix F t u j j') :
    q=q' ∧ f'=shift f ((j:Int)-j') ∧ r+j'=r'+j ∧ shift f r=shift f' r' := by
  have := B.size;have := B.wide
  have read := meet.sight (x':=j'+1) (r₁:=(r:Int)-j+j')
    (by omega) (by omega) (by omega) (by omega) (h.sight size)
  have h₁ := h.found.tone.size
  have h₂ := k₀.found.tone.size
  have := k₀.deep;have := h.deep
  obtain ⟨eq,per,stop⟩ := read.identity (k₀.sight size) (by omega)
  refine ⟨Int.ofNat_inj.mp (congrArg Pitch.q eq),per.symm,by omega,?_⟩
  rw [←per]
  funext x
  unfold shift
  congr 1
  omega

end Deep

end
end GSH.Positive
