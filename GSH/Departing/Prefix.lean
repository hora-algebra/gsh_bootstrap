module

public import GSH.Departing.Window
public import GSH.Orbit.Restrictions

@[expose] public section

/-! The first break after a genuine positive shift is fixed by the
right sight once a full overlap is present. -/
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

variable {σ : Pitch π} {ω : Int}

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem sight (size : Stage F B W) :
    Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j ((r:Int)-j) ρ f r := by
  have a₀ := h.found.look
  rw [h.tone] at a₀
  have := h.forward size;have := B.size
  have := size.step;have := size.interval;have := (size.digit t i).2;have := B.wide
  exact Circuit.Sight.atNext a₀ (by omega) (by omega)

theorem tinyEnds (size : Stage F B W)
    (small : ρ.q≤γ.Q)
    (op : B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) j) :
    (r:Int)-j<100*B.Ys := by
  have k := h.sight size
  exact B.tinyEnds op ⟨k.least,small⟩ k.word fun x l a => (k.clean x l a).alive

theorem largeEnds (size : Stage F B W)
    (large : γ.Q<ρ.q)
    (op : γ.reject π.d γ.m (line R.letter (letters t)) j) : (r:Int)-j<ρ.q := by
  rcases h.inlet.legal with ⟨v,_,_⟩|⟨_,_,_,_,_,v⟩
  · have := v.small;omega
  · exact γ.terminal large (h.sight size).least v (h.sight size).word ρ.size op

theorem identity (size : Stage F B W)
    (a : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω)
    (long : ρ.q+σ.q≤(r:Int)-j) : ρ=σ ∧ f=f' ∧ (r:Int)=ω := by
  have := a.long;have := ρ.size;have := σ.size;have := B.wide;have := B.size
  exact (h.sight size).identity a (by omega)

theorem brief (size : Stage F B W)
    (a : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω)
    (early : (r:Int)-j<10*B.Ys) :
    f≠f' ∧ (r:Int)-j<ρ.q+σ.q := by
  have := a.long;have := h.passed
  constructor
  · rintro rfl
    exact (h.sight size).stop (a.clean r (by omega) (by omega)) (a.word r (by omega) (by omega))
  · apply Classical.byContradiction
    intro z₀
    have := (h.identity size a (by omega)).2.2
    omega

theorem narrow (size : Stage F B W)
    (a : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω)
    (early : (r:Int)-j<10*B.Ys) (same : ρ.q=σ.q) :
    (r:Int)-j<ρ.q := by
  have k := h.sight size
  have := a.long
  apply Classical.byContradiction
  intro bad
  apply (h.brief size a early).1
  exact one_at ρ.pos k.least.2.1 (by rw [same];exact a.least.2.1)
    (l:=j) (r:=r) (by omega) fun x l u => (k.word x l u).symm.trans (a.word x l (by omega))

end View

end
end GSH.Departing
