module

public import GSH.Across.Joined

@[expose] public section

/-! Endpoint and command comparison for an acknowledged
positive left. The reference and actual ages may differ. -/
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

open Positive
variable {U' : Panel W w' T u} {a₅ : H}
  {w₂ : N.Arm} {ρ' : Pitch π} {nn : Nat}
variable (one : WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U)
    (two : WithPanel F B C₁ u i' j' ρ' r' q f' c' h₀ β' e' α' ℓ₁ a₃ v₁ w' o' P₀ a' b' U')
    (d₀ : Deep F B C₁ t i j r q f c h₀ β y e α ℓ₀ (U.run.count R) pad₀ a₂ a₄ v₀ v₂)
    (d₂ : Deep F B C₁ u i' j' r' q f' c' h₀ β' y e' α' ℓ₁ (U'.run.count R) pad₁ a₃ a₄ v₁ v₂)
include one two d₀ d₂

theorem central (ctrl : Counted W N) (slide : Slide R w w' b b')
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag) (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag) :
    ∀ z, CentralEnd (T:=T) P₀ w o t a b z ↔ CentralEnd (T:=T) P₀ w' o' u a' b' z := by
  refine ctrl.endpoints slide one.over two.over d₀.joins d₂.joins d₀.shifted.1
    d₂.shifted.1 d₀.shifted.2 ?_
  intro no
  rw [d₀.request] at no
  exact ⟨safe.resolve_left (by simp [no]),safe'.resolve_left (by simp [no])⟩

theorem together
    (laws : Laws T) (atLast : AtLast F) (fin : F.Final)
    (size : Stage F B W) (ctrl : Counted W N)
    (past : TwinSuffix T W w w' b b' o o' t u)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (high' : HighOrigin P₀ w' o' (F.actual u hb) nn a' b' n₁ i')
    (pure : Plain F S t i j) (pure' : Plain F S u i' j')
    (safe : π.plain h₀=true ∨ v₀.tag=v₂.tag) (safe' : π.plain h₀=true ∨ v₁.tag=v₂.tag) :
    Joined F S t u i i' j j' ∧ Boundary.Close F t u j j' := by
  have both := central one two d₀ d₂ ctrl past.slide safe safe'
  have l : j≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) pure.stop) (Nat.le_of_lt pure.active.2.2.2.1)
  have r : j'≤F.stop u :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) pure'.stop) (Nat.le_of_lt pure'.active.2.2.2.1)
  have equal := Boundary.close atLast fin past high high' (by rw [one.cut];exact l) both
  rw [one.cut,two.cut] at equal
  have tail := twin laws past
  rw [one.cut,two.cut] at tail
  exact ⟨⟨pure,pure',equal.next ((one.ground size d₀.head).land pure.active l)
    ((two.ground size d₂.head).land pure'.active r),tail⟩,equal⟩

end
end GSH.Across
