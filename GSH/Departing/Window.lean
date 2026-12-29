module

public import GSH.Departing.Report
public import GSH.Arrivals.Small

@[expose] public section

/-! The displacement read by the shifted gate falls inside the
genuine count window even when the two periods already disagree. -/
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


private theorem inside {p₁ z₁ a m : Int} (pos : 0<p₁) (big : 0≤z₁)
    (low : -z₁≤m-p₁*a) (high : m-p₁*a≤z₁) :
    -z₁≤m/p₁-a ∧ m/p₁-a≤z₁ := by
  have h : z₁≤z₁*p₁ := by
    have f := Int.mul_le_mul_of_nonneg_left (show 1≤p₁ by omega) big
    rwa [Int.mul_one] at f
  rw [Int.mul_comm p₁ a] at low high
  have u : a-z₁≤m/p₁ := (Int.le_ediv_iff_mul_le pos).mpr (by rw [Int.sub_mul];omega)
  have v : m/p₁<a+z₁+1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by
    rw [Int.add_mul,Int.add_mul,Int.one_mul];omega)
  omega

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem near (size : Stage F B W) (early : (r:Int)-j≤100*B.Ys) :
    -π.Z≤(r-((i:Int)+F.zeta t i)-B.reach)/ρ.q-v₀.face.age N.s ∧
      (r-((i:Int)+F.zeta t i)-B.reach)/ρ.q-v₀.face.age N.s≤π.Z := by
  have := h.inlet.actual.measured
  have := h.inlet.actual.cut
  have lo := h.close;unfold nearLead at lo
  have := h.nearby;have := h.passed
  have := h.inlet.phase.1;have := h.inlet.phase.2
  have := (size.digit t i).2
  have := size.reach;have := size.interval
  have := B.wide;have := size.sizes.spare
  have := ρ.size;have := ρ.pos
  exact inside ρ.pos (by omega) (by omega) (by omega)

theorem right (size : Stage F B W) (yes : (reply F B t i r c).later=true)
    (brief : (r:Int)-j≤2*π.d)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y) :
    Terminal.Right S ((reply F B t i r c).bare (j-r)) h₁ := by
  rw [h.found.bare yes (by omega) (by have := h.passed;omega),
    show (r:Int)+(j-r)=j by omega]
  exact seen.permitted (size.valid t) (by have := size.headroom;have := size.reach;omega)

theorem small (size : Stage F B W) (yes : (reply F B t i r c).later=true)
    (early : (r:Int)-j≤100*B.Ys)
    (lit : (reply F B t i r c).extra=true)
    (u₁ : Short γ.Q (reply F B t i r c).q (reply F B t i r c).phase)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (other : (own C₀ h₁).native u₁.typeOf →
      (¬(own C₀ h₁).atPhase u₁.typeOf (u₁.phase (j-r))) ∧ (r:Int)-j<ρ.q) :
    B.NearHit (reply F B t i r c) (F.zeta t i) h₀ (S.east h₁)
      (-(B.error i (F.zeta t i) r e)) := by
  have b := h.limit size early;unfold error at b
  refine (h.actual size yes).small u₁ lit b (h.near size early) seen.1 ?_ ?_
  · apply (h.found.vantage size.headroom).landing (k:=e) rfl (h.found.east yes (by omega) (by omega))
    exact seen.physical (size.valid t) (by have := size.headroom;have := size.reach;omega) h.west.1.1 (by
      have := h.inlet.actual.cut;omega)
  · intro nat
    obtain ⟨no,lt⟩ := other nat
    exact ⟨no,by have := h.passed;omega,lt,h.right size yes (by have := ρ.size;have := ρ.pos;omega) seen⟩

end View

end
end GSH.Departing
