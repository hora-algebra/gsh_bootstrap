module

public import GSH.Positive.Evidence

@[expose] public section

/-! On a deep agreement a small-period directed start is
ruled out by the actual count veto. -/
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


theorem scope (size : Stage F B W) :
    B.Scope (j:=h.found.tone) (reply F B t i r c) i (β+y) r j β e (some h₀) :=
  h.confirmed.scope ⟨size.reach,by have := size.short;have := size.scale;omega⟩
    size.step h.deep

theorem off (size : Stage F B W) (t₀ : S.tag) (out : Out p M V) (z : Int) :
    ¬B.NearHit (reply F B t i r c) (β+y) t₀ out z := by
  intro hit
  have live : (reply F B t i r c).later=true := by
    obtain ⟨_,_,_,_,_,v,_⟩ := hit
    exact v.live
  have d : Digit S.F.N (β+y) := by rw [h.head.sum];exact size.digit t i
  have p := B.rangeEdge size.interval size.reach h.close d h.source.phase h.edge
  have v : B.Vantage (reply F B t i r c) (F.grid t) F.P.B i (β+y) := by
    rw [h.head.sum]
    exact h.found.vantage size.headroom
  apply h.confirmed.exact h.pos h.found.hit.run.run.least h.found.period
    (h.scope size) h.deep p.1 v h.receive _ hit
  intro x l u
  exact h.found.east live (by omega) (by omega)

theorem noStart (size : Stage F B W)
    (env : Script B t table W o w) (free : ((desk F B table ν).calls t i).mark=none)
    (small : (q:Int)≤γ.Q) :
    Pointed F B table ν t i=none := by
  cases yes : Pointed F B table ν t i with
  | none => rfl
  | some addr =>
    obtain ⟨v,_,t₀,out,hit⟩ := origin h.found env free yes
    rw [←h.head.sum] at hit
    rcases hit with ⟨_,_,_,k,_⟩|bad
    · have p : (reply F B t i r c).q=q := h.found.shared.count
      have big := k.1.large
      omega
    exact (h.off size _ _ _ bad).elim

end Deep

end
end GSH.Positive
