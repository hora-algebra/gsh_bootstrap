module

public import GSH.Departing.Prefix

@[expose] public section

/-! All three physical right cases have one of two forms at
the cut. A periodic right must advertise its exact small necklace
or an allowed phase of a large one. -/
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


def Coded (C₀ : Equipment S D γ.Q) (h₁ : S.tag) (q : Int) (f : High.Line A) (j : Nat) :=
  (∃ s₀ : Short γ.Q q f, (own C₀ h₁).atPhase s₀.typeOf (s₀.phase j)) ∨
    (γ.Q<q ∧ (own C₀ h₁).lamp=none ∧ ∃ b, γ.allowed q f j b)

theorem coded (pat : Pattern γ σ.q f' j α (C₀.params h₁).lamp (C₀.offset h₁))
    (typ : (S.F.info h₁).1=.positive) : Coded C₀ h₁ σ.q f' j := by
  have w := (own_positive C₀ typ).1
  rcases pat with ⟨s₀,a,_⟩|⟨l,n,_,_,_,b⟩
  · exact .inl ⟨s₀,w.trans a⟩
  · exact .inr ⟨l,w.trans n,α,b⟩

def Quiet (_F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (j : Nat) (h₁ : S.tag) :=
  B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) j ∧
    γ.reject π.d γ.m (line R.letter (letters t)) j ∧ (own C₀ h₁).lamp=none

def Contrast (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (j r : Nat) (h₁ : S.tag) :=
  Quiet F B t j h₁ ∨ ((r:Int)-j<10*B.Ys ∧ ∃ σ : Pitch π, ∃ f' ω,
    Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) σ f' ω ∧
      Coded C₀ h₁ σ.q f' j)

namespace View
variable (h : View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀)
include h

theorem shallow (size : Stage F B W) (a : Contrast F B t j r h₁) :
    (r:Int)-j≤100*B.Ys := by
  have := B.size
  rcases a with ⟨op,k,_⟩|⟨l,_⟩
  · by_cases v : ρ.q≤γ.Q
    · have := h.tinyEnds size v op;omega
    · have := h.largeEnds size (by omega) k;have := ρ.size;have := B.wide;omega
  · omega

theorem foreign (size : Stage F B W) (a : Contrast F B t j r h₁)
    (s₀ : Short γ.Q (reply F B t i r c).q (reply F B t i r c).phase)
    (nat : (own C₀ h₁).native s₀.typeOf) :
    (¬(own C₀ h₁).atPhase s₀.typeOf (s₀.phase (j-r))) ∧ (r:Int)-j<ρ.q := by
  obtain ⟨m,n⟩ := nat
  have no : (own C₀ h₁).lamp≠none := by rw [n];simp
  rcases a with ⟨_,_,eq⟩|⟨b,σ,f',ω,z,code⟩
  · exact (no eq).elim
  rcases code with ⟨s₁,d⟩|⟨_,eq,_⟩
  · have le := h.brief size z b
    have one : (own C₀ h₁).lamp=some (s₁.entry j) := d
    have two : (reply F B t i r c).q=ρ.q := (h.found.timed h.exact.symm).1
    have same := s₀.size s₁ (congrArg Prod.fst (Option.some.inj (n.symm.trans one)))
    refine ⟨?_,h.narrow size z b (by omega)⟩
    intro old
    have eq := s₀.exact s₁ (x:=j-r) (y:=j) (Option.some.inj (old.symm.trans one))
    rw [h.found.period,Orbit.trans,show (r:Int)+(j-r)=j by omega] at eq
    apply le.1
    funext x
    have := congrFun eq (x-j)
    unfold shift at this
    rwa [show (j:Int)+(x-j)=x by omega] at this
  · exact (no eq).elim

end View

end
end GSH.Departing
