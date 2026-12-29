module

public import GSH.Across.Turning

@[expose] public section

/-! The full positive instance, including the right age and the
actual amount of padding between its two arms. -/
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

theorem positive (short : L≤80*g.base) (sc : Counter.Fits N.s g)
    (size : Stage F B W) (div : F.P.program.S∣B.step)
    (seen : Circuit.Receiver S (F.grid t) j h₀ y)
    (dst : Outlet C₁ N B.reg ρ f B.step r j h₀ a₄ v₂)
    (age : directedAge R q (shift f r) r j=v₂.face.age N.s) :
    ∃ pad, Positive.Deep F B C₁ t i j r q f c h₀ β y e α ℓ₀
      (U.run.count R) pad a₂ a₄ v₀ v₂ := by
  obtain ⟨pad,hit⟩ := h.link sc dst.valid age
  exact ⟨pad,h.found,h.facing size div seen,seen,h.west.2,h.deep,h.close,
    by rw [h.tone];exact h.inlet,by rw [h.tone];exact dst,
    by rw [h.tone,←age];exact h.edge,hit,h.found.stored short h.hit⟩

theorem sending :
    B.Sending C₁ h.found.tone f i r j β e h₀ (some h₀) :=
  ⟨h.west.1.1,
    .inr ⟨rfl,h.west.2,h.deep,_,_,_,_,h.close,by rw [h.tone];exact h.inlet⟩⟩

theorem mismatch (size : Stage F B W) (div : F.P.program.S∣B.step)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (dst : B.Eastward C₁ (line R.letter (letters t)) (F.grid t) ρ f r j y h₁)
    (ne : h₀≠h₁)
    (env : Script B t table W o w) (free : ((desk F B table ν).calls t i).mark=none)
    (west : PowerTrials.West (S.X.atKey key) S.B h₀ β (j-i:Int) mc
      (High.cut (fromGap R.letter t i) 0 (j-i:Int))) :
    Station.payment (T:=T) (pair (S.west h₀) (S.east h₁)) none
      (total F t i) (F.steady S (desk F B table ν) t i) := by
  have sight := (h.sight size).atNext (x₁:=j) (len':=10*B.Ys) (Int.le_refl _) (by have := h.deep;omega)
  have move := h.spins size div
  have pass := h.found.checked env free size.toRange move
    (fun _ _ => by rw [h.west.2];simp) h.sending seen (.inr ⟨_,_,_,sight,dst⟩) ne (fromGap R.letter t i)
  rw [issued h.available]
  apply S.extra _ pass ne west seen.1
  rw [pitch size.toFits h.available move]
  exact seen.physical (size.valid t) (by have := size.headroom;have := size.reach;omega)
    h.west.1.1 (by have := h.inlet.actual.cut;omega)

end WithPanel
end
end GSH.Across
