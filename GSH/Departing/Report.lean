module

public import GSH.Departing.Store
public import GSH.Arrivals.Pay

@[expose] public section

/-! The positive occurrence seen from its left endpoint. -/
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

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem actual (size : Stage F B W)
    (yes : (reply F B t i r c).later=true) :
    B.Actual C₁ (reply F B t i r c) ρ f i (F.zeta t i) ℓ₀ r j h₀ β e α a₂ v₀ :=
  ⟨h.inlet,h.west,(h.found.vantage size.headroom).steady,h.found.timed h.exact.symm,
    yes,h.found.period,by rw [h.exact];exact h.found.hit.run.run.least⟩

theorem silent (size : Stage F B W)
    (yes : (reply F B t i r c).later=true)
    (early : (r:Int)-j≤100*B.Ys) :
    Terminal.informed C₀ N (Point s g B.early) (F.zeta t i) (some (reply F B t i r c))=none := by
  have := size.sizes.spare
  have := B.wide;have := B.size
  have := size.interval;have := size.reach
  have := (size.digit t i).2
  have := h.inlet.phase.1;have := h.inlet.phase.2
  have := h.inlet.nominal.1;have := h.inlet.nominal.2
  have := ρ.size;have := h.passed
  have c₁ := h.close;unfold nearLead at c₁
  exact (h.actual size yes).silent C₀ _ (by omega) (by omega) (by omega)

theorem limit (size : Stage F B W) (early : (r:Int)-j≤100*B.Ys) :
    -(300*B.Ys)≤B.error i (F.zeta t i) r e ∧ B.error i (F.zeta t i) r e≤300*B.Ys := by
  unfold error
  have := h.inlet.nominal.1;have := h.inlet.nominal.2
  have := h.inlet.actual.cut
  have := size.interval;have := size.reach
  have := (size.digit t i).2
  have := B.wide;have := h.passed
  omega

end View

end
end GSH.Departing
