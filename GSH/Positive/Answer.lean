module

public import GSH.Positive.Action

@[expose] public section

/-! A common low tag fixes the phase correction. In the plain
case the phase is immaterial to the proposal. -/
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

variable (k₀ : Deep F B C₁ u i' j' r' q f' c' h₀ β' y e' α' ℓ₁ m₁ pad₁ a₃ a₄ v₁ v₂)
include k₀

theorem orient (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag)
    (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag) (active : π.plain h₀=false) : α=α' := by
  have no : π.plain h₀≠true := by simp [active]
  have eq := (safe.resolve_left no).trans (safe'.resolve_left no).symm
  have same := h.source.actual.high.symm.trans
    ((congrArg N.name eq).trans k₀.source.actual.high)
  have e : a₂=a₃ := Sum.inr.inj same
  exact h.source.orient.symm.trans ((congrArg C₁.phase e).trans k₀.source.orient)

theorem joint (size : Stage F B W)
    (meet : Boundary.Close F t u j j') (last : r+j'=r'+j)
    (same : shift f r=shift f' r') :
    Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e' :=
  ⟨h.found,k₀.found,h.head,k₀.head,h.receive.1,meet,last,same,
    by have := h.deep;have := B.size;omega,iff_of_true (h.large size) (k₀.large size)⟩

theorem answer (size : Stage F B W) (v : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag)
    (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag)
    (check : S.exactTests h₀ (Sheet F B t i) (F.zeta t i) y) :
    B.calls (send B.early c.seed) none (F.zeta t i) (some (reply F B t i r c))=
      B.calls (send B.early c.seed) none (F.zeta u i') (some (reply F B u i' r' c')) := by
  rw [←h.head.sum,←k₀.head.sum]
  refine h.confirmed.replay k₀.confirmed _ _ v.gap ?_ safe safe'
    ⟨size.reach,by have := size.short;have := size.scale;omega⟩ size.step h.deep (v.switch size) ?_
  · intro active
    have q : h.found.tone=k₀.found.tone := rfl
    unfold overhang
    rw [q]
    have := h.orient k₀ safe safe' active;have := v.gap;omega
  · intro yes
    exact ⟨v.openSeal size yes,h.tests check,h.pos,B.off (h.off size) (k₀.off size)⟩

end Deep

end
end GSH.Positive
