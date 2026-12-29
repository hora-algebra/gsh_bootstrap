module

public import GSH.Across.Found

@[expose] public section

/-! The signed ages used in the two declarations are exactly
the two raw ages. The erased copies give the period multiple. -/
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

theorem left : U.run.leftAge R a=v₀.face.age N.s := by
  have k := h.inlet.actual.measured
  have := h.inlet.actual.cut;have := h.exactStart
  rw [Run.leftAge,h.hit.cover.period,←h.exact]
  exact ((Int.ediv_emod_unique (r:=α) ρ.pos).mpr ⟨by omega,h.inlet.phase⟩).1

theorem right :
    U.run.rightAge R b=directedAge R q (shift f r) r j := by
  have := h.over.motion.past;have := h.over.motion.live
  exact h.track.age P₀.covariant (by omega) (by omega)

theorem edge : Edge ρ r j (directedAge R q (shift f r) r j) := by
  have p := h.found.hit.run.run.least
  have small := residue_small R (Orbit.primitive p r)
  let δ := residue R q (shift f r)
  let u := (j:Int)-r+δ
  have lo := Int.emod_nonneg u (Int.ne_of_gt p.1)
  have hi := Int.emod_lt_of_pos u p.1
  have eq := Int.emod_add_mul_ediv u (q:Int)
  unfold Edge directedAge
  rw [h.exact,Int.mul_neg]
  unfold u δ at *
  omega

theorem link (sc : Counter.Fits N.s g)
    (valid : N.Right v₂)
    (age : directedAge R q (shift f r) r j=v₂.face.age N.s) :
    ∃ z : Int, N.Contact (U.run.count R) z (.long v₀) (.long v₂) := by
  obtain ⟨z,k,_⟩ := h.over.cross.ages
  refine ⟨z,h.inlet.actual.valid,valid,?_⟩
  rw [h.left,h.right,age,sc.period] at k
  exact k

end WithPanel
end
end GSH.Across
