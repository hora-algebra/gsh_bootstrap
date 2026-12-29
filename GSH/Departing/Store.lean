module

public import GSH.Departing.Extend

@[expose] public section

/-! A positive low name is an actual long face. This discharges
the minimum length for locating the small-period information. -/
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

theorem floor : 8*N.s.C≤v₀.face.age N.s :=
  (h.inlet.actual.valid.high _ h.inlet.actual.high).span.1

theorem span (size : Stage F B W) :
    i+probe F B t i+4*W.pre<j := by
  have k := h.inlet.actual.measured
  have a := h.inlet.actual.cut
  have c := h.close
  unfold nearLead at c
  have d := h.floor;have := N.nearC;have := size.sizes.spare
  have := h.inlet.phase.1;have := ρ.pos;have := size.early
  have := h.found.location size.interval
  have := size.reach;have := B.size;have := size.scale
  have v := Int.mul_le_mul_of_nonneg_right (show 1≤ρ.q by omega)
    (show 0≤v₀.face.age N.s by omega)
  rw [Int.one_mul] at v
  omega

theorem active (size : Stage F B W) (small : q≤W.Q₀)
    (short : L≤80*g.base) (text : t=W.project w T o) :
    (reply F B t i r c).informed=true := by
  have := h.span size
  have := h.passed
  obtain ⟨U,_,cover⟩ := h.found.hit.run.run.enclose small text (by omega)
  exact h.found.enclosed short cover (by have := W.wide;have := g.positive;omega)

theorem extra (size : Stage F B W) (small : q≤W.Q₀)
    (short : L≤80*g.base) (text : t=W.project w T o) :
    (reply F B t i r c).extra=true :=
  h.found.gate.mpr ⟨h.found.known.mp (h.active size small short text),h.allowed⟩

theorem late (size : Stage F B W)
    (early : (r:Int)-j≤100*B.Ys)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (atEnd : W.coord w b=j) : (reply F B t i r c).later=true := by
  have := h.passed;have := h.forward size
  have := size.wide;have := size.step;have := B.size
  have h₁ := size.room
  unfold radius at h₁
  have := F.space.large
  exact h.found.later.mpr ⟨high.no_near_compulsory (by omega) (by omega),h.after size⟩

end View

end
end GSH.Departing
