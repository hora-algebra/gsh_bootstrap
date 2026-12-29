module

public import GSH.Departing.Shift

@[expose] public section

/-! Detect the first departure and recover the actual onset. -/
set_option autoImplicit false
namespace GSH.Departing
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

namespace Shift
variable (h : Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀)
include h

theorem examine (size : Stage F B W) :
    ∃ r c, View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ := by
  obtain ⟨lo,hi⟩ := h.far size
  have k := B.size;have := B.wide
  have kq := h.exact;have := ρ.size
  obtain ⟨r,start,_,stop⟩ := FirstBreak.exists_later h.permit.1 (by omega) h.inside
  have test : Detect F B t i r q f :=
    ⟨by change _+(5*B.Ys).toNat≤r;omega,
      stop.sub lo (Nat.le_refl _),by omega,stop.fails⟩
  obtain ⟨c,found⟩ := finding h.available size.toFits test
  exact ⟨r,c,h,found,start,stop.toCleanRun,h.permit.2⟩

end Shift

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem tone : h.found.tone=ρ := by
  have eq := h.exact
  cases ρ
  simp_all [Finding.tone]

theorem after (size : Stage F B W) : B.step≤2*((r:Int)-((F.chart t).scalar i+B.reach)) := by
  have := h.inlet.actual.cut
  have := h.forward size;have := h.passed
  have := h.found.at_probe;have := h.found.location size.interval
  have := (size.digit t i).2;have := scalar F t i
  have := size.step;have := size.scale;have := B.wide;have := B.size
  omega

end View

end
end GSH.Departing
