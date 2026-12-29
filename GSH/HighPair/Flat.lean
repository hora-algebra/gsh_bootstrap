module

public import GSH.HighPair.Written
public import GSH.HighPair.Decision

@[expose] public section

/-! Direct action at unequal tags when the sender has no
periodic displacement. The right can be of any physical kind. -/
set_option autoImplicit false
namespace GSH.HighPair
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

def Flat (C₀ : Equipment S D γ.Q) (R : Raw A g) (t : Tape A M Y g.d)
    (i j : Nat) (h₀ : S.tag) :=
  (∃ family, (S.F.info h₀).1=.ordinary family ∧
    S.G.left h₀ (j-i:Int) (High.cut (fromGap R.letter t i) 0 (j-i:Int))) ∨
  (Written C₀ R t i j h₀ ∧ ∃ key mc,
    West (S.X.atKey key) S.B h₀ (j-i:Int) (j-i:Int) mc
      (High.cut (fromGap R.letter t i) 0 (j-i:Int)))

namespace Flat
variable (h : Flat C₀ R t i j h₀)
include h

theorem left : S.F.L h₀ (j-i:Int) := by
  rcases h with ⟨_,_,a⟩|⟨_,_,_,a⟩ <;> exact a.1

theorem past : i≤j := by have := (S.B.leftShort h.left).1;omega

theorem pass (size : Stage F B W) (env : Environment F B table ν W t i j w b o)
    (ok : F.highOK S t i)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (active : B.Arriving C₁ (line R.letter (letters t)) (plainAt T R t) (F.grid t)
      j y h₁ none)
    (ne : h₀≠h₁) :
    S.Pass ((desk F B table ν).calls t i) (fromGap R.letter t i) (F.zeta t i) := by
  cases eq : tracks F B t i with
  | none => exact inactive ok size.toFits eq env.free _
  | some c =>
    obtain ⟨r,f,hit⟩ := Startup.found ok size.toFits eq
    have known := h.left
    refine hit.checked env.script env.free size.toRange (still F B t i) ?_
      ⟨known,.inl ⟨rfl,rfl,by omega⟩⟩ seen active ne _
    intro small a
    have init := hit.at_probe;have := scalar F t i
    have := size.lag;have : 1000*((j:Int)-i)<S.F.N := (S.B.leftShort known).2
    have := hit.hit.long
    rcases h with ⟨_,p,_⟩|⟨given,_⟩
    · simp [p]
    exact given.inner hit (by omega) small a

theorem direct (size : Stage F B W) (env : Environment F B table ν W t i j w b o)
    (ok : F.highOK S t i) (room : S.F.N≤slack)
    (seen : Circuit.Receiver S (F.grid t) j h₁ y)
    (right : S.G.right h₁ (fromGap R.letter t j) y)
    (active : B.Arriving C₁ (line R.letter (letters t)) (plainAt T R t) (F.grid t)
      j y h₁ none)
    (ne : h₀≠h₁) :
    Direct F S (desk F B table ν) t i j slack (pair (S.west h₀) (S.east h₁)) := by
  have norm : Directed F S (desk F B table ν) t i j S.F.N.toNat
      (pair (S.west h₀) (S.east h₁)) := by
    have openLane := h.pass size env ok seen active ne
    have phys : Physical.Near S.F.N S.F.D (j-i:Int) y (F.zeta t i) := by
      rw [size.toFits.site (F.inside ok.1 ok.2.1.1)]
      exact seen.physical (size.valid t) (by have := size.headroom;have := size.reach;omega)
        h.left (by omega)
    have pay : Station.payment (T:=T) (pair (S.west h₀) (S.east h₁)) none
        (total F t i) (F.steady S (desk F B table ν) t i) := by
      rw [issued ok]
      rcases h with ⟨_,_,west⟩|⟨_,_,_,west⟩
      · exact S.ordinary _ openLane ne west right (by rw [fromGap_move];exact fun _ _ _ => rfl) phys _
      · exact S.extra _ openLane ne west seen.1 phys _
    have e := defaultAt ok pay.2.1
    have := scalar F t i;have := (size.digit t i).2;have : 0<(j:Int)-i ∧ 1000*((j:Int)-i)<S.F.N := S.B.leftShort h.left
    exact ⟨ok,⟨_,pay⟩,by omega,by omega⟩
  exact undelayed norm (by omega)

end Flat
end
end GSH.HighPair
