module

public import GSH.Positive.Same

@[expose] public section

/-! Agreement for positive shifts. The guard calculation for a
small period is used both on the calls and on their actual starts. -/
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

theorem linked
    (size : Stage F B W)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j') (meet : Boundary.Close F t u j j')
    (flat : Ground F t i j y d) (flat' : Ground F u i' j' y d₁)
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag)
    (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag)
    (check : S.exactTests h₀ (Sheet F B t i) (F.zeta t i) y)
    (accept : Accepts F S (desk F B table ν) t u i i' (S.read h₀)) :
    Settled F S (desk F B table ν) t u i i' j j' (S.read h₀) := by
  obtain ⟨_,_,last,phase⟩ := h.same k₀ size meet.toSuffix
  have pair := h.joint k₀ size meet last phase
  have same := h.answer k₀ size pair safe safe' check
  by_cases large : γ.Q<(q:Int)
  · exact pair.finish size l l' joint accept flat flat' (.inr (.inl large)) same
  have read := pair.compare l.script l'.script l.free l'.free same
  exact settled meet.toSuffix joint flat flat' (accept _ read) (fun _ =>
    .inl ⟨h.noStart size l.script l.free (by omega),
      k₀.noStart size l'.script l'.free (by omega)⟩)

theorem success (laws : Laws T)
    (size : Stage F B W)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j') (meet : Boundary.Close F t u j j')
    (flat : Ground F t i j y d) (flat' : Ground F u i' j' y d₁)
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag)
    (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag)
    (offer : S.Far key veto (Sheet F B t i) (line R.letter (letters t)) i
      (F.zeta t i) (S.F.lev K.n).L .positive h₀ β (j-i:Int) y)
    (left : PowerTrials.West (S.X.atKey key) S.B h₀ β' (j'-i':Int) (S.F.lev K.n).L
      (cut (fromGap R.letter u i') 0 (j'-i':Int))) :
    Settled F S (desk F B table ν) t u i i' j j' (S.read h₀) :=
  h.linked k₀ size l l' joint meet flat flat' safe safe' offer.checks
    (Rejoin.reserve laws joint offer left k₀.head.sum)

end Deep

end
end GSH.Positive
