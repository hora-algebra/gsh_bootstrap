module

public import GSH.Across.Ages

@[expose] public section

/-! The same periodic interval permits each translated angular
test and also permits the later choice of the first site. -/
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


namespace WithPanel
variable (h : WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U)
include h

theorem displacement (size : Stage F B W) :
    (e*B.step).toNat=(e*B.step:Int) ∧
    Periods.onset S≤S.F.N.toNat ∧ i+(e*B.step).toNat+500*s.R≤r := by
  have := h.forward size
  have := size.step;have := B.size;have := size.wide
  have := h.inlet.actual.cut;have := h.inlet.nominal.1
  have := h.deep
  have := Periods.limits S
  omega

theorem spins (size : Stage F B W) (div : F.P.program.S∣B.step) :
    Spins F B t i e := by
  have := size.interval;have := size.scale;have := size.reach
  have := S.F.toFrame.positive
  have := F.space.align;have := F.space.room
  have := h.displacement size
  have low := h.allowed.1.low F.space.align
  have tiled : (F.actual t h.available.1).Tiled F.P (F.o t) := rfl
  obtain ⟨k,eq⟩ := Int.dvd_trans div (Int.dvd_mul_left e B.step)
  have window := tiled.window (p:=i) (K:=B.reach.toNat) (H:=S.F.N.toNat)
    (J:=(e*B.step).toNat) (j:=k) low
    (by rw [Int.mul_comm k];omega) (by omega) (by have := size.delay;omega) (by omega)
  intro x lo hi
  rw [←(h.displacement size).1]
  exact window _ (by omega) (by omega)

theorem facing (size : Stage F B W) (div : F.P.program.S∣B.step)
    (seen : Circuit.Receiver S (F.grid t) j h₀ y) :
    Facing F B t i j h₀ β y e :=
  faces size.toFits h.available h.west.1.1 h.inlet.actual.cut (h.spins size div) seen

theorem ground (size : Stage F B W)
    (head : Facing F B t i j h₀ β y e) :
    Ground F t i j y (e*B.step).toNat := by
  obtain ⟨eq,before,late⟩ := h.displacement size
  have := scalar F t i
  have := head.cut;have := head.sum
  have := h.inlet.nominal.2
  have := F.space.align;have := s.large
  have := size.interval;have := size.reach;have := size.scale
  exact ⟨by omega,by omega,.inr ⟨_,_,h.allowed.1.low F.space.align,by omega,late⟩⟩

end WithPanel
end
end GSH.Across
