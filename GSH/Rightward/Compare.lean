module

public import GSH.Rightward.Raised

@[expose] public section

/-! Dichotomy for a displaced sender. In the second case both sides
can read the same final phase, including the absolute end position. -/
set_option autoImplicit false
namespace GSH.Rightward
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
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {len x₁' x₂' z₁' z₂' : Int}

namespace End
variable (a₀' : End F B C₁ t j h₁ y)
include a₀'

theorem raised (kind : (S.F.info h₁).1=.positive) :
    ∃ ρ f r a₄ v₂, Raised T R B C₁ t j h₁ ρ f r a₄ v₂ := by
  rcases a₀'.form with ⟨_,_,_,k⟩|⟨_,p,_⟩|c
  · rw [kind] at k;contradiction
  · exact (p kind).elim
  exact c

theorem split :
    Quiet F B t j h₁ ∨ ∃ σ : Pitch π, ∃ f' ω,
      Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω ∧
      Coded C₀ h₁ σ.q f' j ∧
      B.Eastward C₁ (line R.letter (letters t)) (F.grid t) σ f' ω j y h₁ := by
  rcases a₀'.form with ⟨q,_⟩|⟨_,_,σ,f',ω,p⟩|⟨σ,f',r,a₄,v₂,p⟩
  · exact .inl q
  · exact .inr ⟨σ,f',ω,p.sight,.inl ⟨p.real.small,p.phase⟩,.inl p.real⟩
  exact .inr ⟨σ,f',r,p.sight,p.code,p.east F y⟩

end End

variable (h : Departing.View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem choose (a₀' : End F B C₁ t j h₁ y) (size : Stage F B W) :
    Contrast F B t j r h₁ ∨
    (10*B.Ys≤(r:Int)-j ∧
      B.Eastward C₁ (line R.letter (letters t)) (F.grid t) ρ f r j y h₁) := by
  rcases a₀'.split with ordinary|⟨σ,f',ω,sight,yes,entry⟩
  · exact .inl (.inl ordinary)
  by_cases s : (r:Int)-j<10*B.Ys
  · exact .inl (.inr ⟨s,σ,f',ω,sight,yes⟩)
  obtain ⟨rfl,rfl,rfl⟩ := h.identity size sight
    (by have := σ.size;have := ρ.size;have := B.wide;have := B.size;omega)
  exact .inr ⟨by omega,entry⟩

theorem aligned (size : Stage F B W) (far : 10*B.Ys≤(r:Int)-j)
    (p₀ : Raised T R B C₁ t j h₁ σ f' r' a₄ v₂) :
    Raised T R B C₁ t j h₁ ρ f r a₄ v₂ := by
  obtain ⟨rfl,rfl,d⟩ := h.identity size p₀.sight
    (by have := σ.size;have := ρ.size;have := B.wide;have := B.size;omega)
  have : r'=r := by omega
  subst r'
  exact p₀

theorem done (size : Stage F B W) (limit : γ.Q≤W.Q₀)
    (room : S.F.N+B.reach≤slack)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (env : Environment F B table ν W t i j w b o)
    (dest : End F B C₁ t j h₁ y)
    (west : PowerTrials.West (S.X.atKey key) S.B h₀ β (j-i:Int) mc
      (cut (fromGap R.letter t i) 0 (j-i:Int))) :
    HighPair.Direct F S (desk F B table ν) t i j slack (pair (S.west h₀) (S.east h₁)) ∨
    (10*B.Ys≤(r:Int)-j ∧
      B.Eastward C₁ (line R.letter (letters t)) (F.grid t) ρ f r j y h₁) :=
  (choose h dest size).imp_left fun a =>
    HighPair.undelayed (h.directs size high.fit limit a dest.seen high env.seam env.script
      env.free west) (by omega)

end
end GSH.Rightward
