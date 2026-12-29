module

public import GSH.Departing.Clear
public import GSH.Positive.Success

@[expose] public section

/-! A positive sender provides only the left part of an unmarked
periodic word. The end is determined from the supplied continuation. -/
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


structure Shift (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (i j : Nat) (ρ : Pitch π) (q : Nat) (f : High.Line A)
    (h₀ : S.tag) (β e α ℓ₀ : Int) (a₂ : H) (v₀ : N.Arm) : Prop where
  available : F.highOK S t i
  west : Visible S h₀ β
  inlet : Inlet C₁ N B.reg ρ f B.step i ℓ₀ j h₀ β e α a₂ v₀
  close : nearLead π i ℓ₀
  nearby : ℓ₀≤i+2*π.d
  exact : ρ.q=q
  permit : Periods.Permit S t R i j q f
  inside : j≤headAt t

structure View (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (i j : Nat) (ρ : Pitch π) (r q : Nat)
    (f : High.Line A) (c : Sample A M Y s g)
    (h₀ : S.tag) (β e α ℓ₀ : Int) (a₂ : H) (v₀ : N.Arm) : Prop
    extends Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀ where
  found : Finding F B t i r q f c
  passed : j≤r
  allowed : Periods.Permit S t R i r q f

namespace Shift
variable (h : Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀)
include h

theorem forward (size : Stage F B W) : B.step≤e*B.step ∧
    (i:Int)+B.step<j := by
  have := h.inlet.actual.cut;have := h.inlet.forward
  have := h.inlet.nominal
  have := (S.B.leftShort h.west.1.1).1
  have := size.step;have := B.size
  have a := Int.mul_le_mul_of_nonneg_right (show 1≤e by omega) (show 0≤B.step by omega)
  rw [Int.one_mul] at a
  omega

theorem far (size : Stage F B W) :
    i+Periods.onset S≤i+probe F B t i ∧
    (i:Int)+probe F B t i+900*B.Ys<j := by
  have := Periods.limits S
  have eq : (i:Int)+probe F B t i=(F.chart t).scalar i+B.reach := size.position t i
  have := scalar F t i
  have := (size.digit t i).2
  have := size.lag;have := size.interval;have := B.wide
  have := h.forward size;have := size.step;have := B.size
  omega

end Shift

end
end GSH.Departing
