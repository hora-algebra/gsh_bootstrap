module

public import GSH.Return.Confirm

@[expose] public section

/-! Numerical decision on a clean, unmarked physical high agreement. -/
set_option autoImplicit false
namespace GSH.Return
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
variable {role : Physical.Role K.n} {display : Int → Prop}
open PowerTrials
open Rightward HighPair

open GSH.Across
variable {U' : Panel W w' T u}
variable (cfg : Scheme F B W slack)
    (exA : Encounter F B table ν P₀ w o a b i j t)
    (exB : Encounter F B table ν P₀ w' o' a' b' i' j' u)
    (past : TwinSuffix T W w w' b b' o o' t u)
    (bill : Receipt F B C₁ table ν P₀ w o a b i j t h₀ y)
include cfg exA exB past bill

theorem compare (arm : Equipped F B C₁ P₀ w' a' i' j' u h₁) :
    Verdict F S (desk F B table ν) t u i i' j j' slack (pair (S.west h₁) (S.east h₀)) := by
  have win := exA.sides exB cfg past
  have dst := bill.dest.moved cfg.size win (exA.limited cfg.size.toFits)
    (exB.limited cfg.size.toFits)
  rcases arm with ⟨k,stand⟩|⟨σ,q,f,β,e,α,ℓ₀,a₂,v₀,G₀,key,launch,clean,step,pos,first,west⟩
  · by_cases eq : h₁=h₀
    · subst h₁
      exact flat cfg exA exB past bill k stand
    exact .inl (stand.flat.direct cfg.size exB.env exB.pure.active cfg.side
      dst.seen dst.right dst.active eq)
  obtain ⟨r,c,view⟩ := launch.examine cfg.size
  obtain ⟨_,_,high⟩ := exB.present
  rcases Rightward.done view cfg.size cfg.limit cfg.room high exB.env dst west with paid|⟨far,access⟩
  · exact .inl paid
  obtain ⟨U,pl⟩ := Across.withPanel view cfg.size exB.env.lit high clean step exB.env.seam
    pos first far
  by_cases eq : h₁=h₀
  · subst h₁
    exact motion cfg exA exB past bill pl west
  have paid := pl.mismatch cfg.size cfg.grid dst.seen access eq exB.env.script exB.env.free west
  have side : Facing F B u i' j' h₁ β (F.zeta u i'-β) e :=
    ⟨west.1,by omega,launch.inlet.actual.cut,pl.spins cfg.size cfg.grid⟩
  have := cfg.side
  have := (cfg.size.digit u i').2
  have := launch.inlet.nominal.1;have := launch.inlet.nominal.2
  exact .inl (delayed (pl.ground cfg.size side) exB.pure.active (by omega) (by omega) paid)

end
end GSH.Return
