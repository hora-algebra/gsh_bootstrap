module

public import GSH.Rejoin.Idle
public import GSH.Greeting.Current
public import GSH.Correspond.Relative

@[expose] public section

/-! Actual readings on positive shifts, before comparing two tapes. -/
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


structure Deep (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (i j r q : Nat) (f : High.Line A) (c : Sample A M Y s g)
    (h₀ : S.tag) (β y e α ℓ₀ m₀ pad₀ : Int) (a₂ a₄ : H) (v₀ v₂ : N.Arm) : Prop where
  found : Finding F B t i r q f c
  head : Facing F B t i j h₀ β y e
  receive : Circuit.Receiver S (F.grid t) j h₀ y
  pos : (S.F.info h₀).1=.positive
  deep : 10*B.Ys≤(r:Int)-j
  close : nearLead π i ℓ₀
  source : Inlet C₁ N B.reg found.tone f B.step i ℓ₀ j h₀ β e α a₂ v₀
  target : Outlet C₁ N B.reg found.tone f B.step r j h₀ a₄ v₂
  edge : Edge found.tone r j (v₂.face.age N.s)
  joins : N.Contact m₀ pad₀ (.long v₀) (.long v₂)
  informed : (reply F B t i r c).informed=true

namespace Deep
variable (h : Deep F B C₁ t i j r q f c h₀ β y e α ℓ₀ m₀ pad₀ a₂ a₄ v₀ v₂)
include h

theorem confirmed : B.Confirm C₁ (reply F B t i r c) h.found.tone f i ℓ₀ r j β e y α m₀
      (overhang h.found.tone r j (v₂.face.age N.s) α) pad₀ (-pad₀) h₀ a₂ a₄ v₀ v₂ := by
  refine B.interpreted h.source h.target h.head.left h.receive.1 h.joins ?_
    (.inl h.informed) h.close h.edge
  rw [h.head.sum]
  exact h.found.timed rfl

theorem shifted : N.shifted v₀.tag ∧ N.shifted v₂.tag :=
  ⟨⟨a₂,h.source.actual.high⟩,⟨a₄,h.target.name⟩⟩

theorem request : N.plain v₂.tag=π.plain h₀ := by
  rw [Machine.state h.target.name,h.target.tag]

theorem large (size : Stage F B W) :
    B.step≤2*(Startup.span F t i r-B.reach) := by
  have := h.source.forward
  have := h.head.offset
  have := size.step
  have := B.size;have := B.wide;have := B.high
  have := size.interval
  have := h.deep;have := h.head.width;have := h.head.sum
  have := (size.digit t i).2
  have min := Int.mul_le_mul_of_nonneg_right (show 1≤e by omega) (show 0≤B.step by omega)
  rw [Int.one_mul] at min
  unfold Startup.span
  omega

end Deep

end
end GSH.Positive
