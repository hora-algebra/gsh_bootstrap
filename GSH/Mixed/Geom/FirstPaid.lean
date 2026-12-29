module

public import GSH.Mixed.Geom.FirstSpend

@[expose] public section

/-! The exact announcement survives restriction even when the first offered
gap lies beyond the next visit. A bound on its charged distance is enough. -/
set_option autoImplicit false
namespace GSH.Relocation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y : Int}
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

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}



variable {v v' : Tape A M Y g.d}
    {x₀ x₁ n₀ m₀ n₁' m₁ n₃ m₃ p₃ a₃ k₃ j₃ q₃ j₄ fore aft fore' aft' : Nat}
    {G : Board K H Y g.d} 


set_option maxHeartbeats 1500000 in
theorem clipped (fit : Fits F B) (laws : Laws T) (wf : WellFormed L t) (new : WellFormed L v)
    (past : SamePast t v x₀) (eq : (F.line t).Exposed (F.line v) x₀)
    (live : Alive (F.line t) i)
    (cost : (F.line t).clock s.δ i+143*s.δ < (F.line t).clock s.δ x₀)
    (table : Y → Intervals.Table s S) (ν : Int) :
    Retains F S (desk F B table ν) t v i i 0 0 := by
  have small : (F.line t).next i < x₀ := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F.line t).ordered s.δ no
    have := (F.measured t wf).cost_high live.1
    omega
  have ok := highBefore fit wf live.2 (Nat.lt_trans small eq.live)
  have ready : F.SmoothCommon S t v i :=
    ⟨ok,new,(past.shorter (Nat.le_of_lt small)).smooth _,Nat.lt_trans small eq.other⟩
  have prompt : F.SmoothPrompt S (desk F B table ν) := Startup.prompt _ _ _ _ laws
  have data := ready.same_steady prompt
  refine ⟨ready.rate laws,by rw [data],by rw [data],by rw [ready.next],?_,ready.ok_iff prompt⟩
  have one := request_same B laws ready table ν
  have target : F.firstAt S (desk F B table ν) t i ≤ x₀ := by
    apply Nat.le_of_not_gt
    intro no
    have := first_limit fit ok table ν
    have := (F.line t).ordered s.δ (Nat.le_of_lt no)
    omega
  exact (Seen.scan eq.same eq.live eq.other (Or.inl one)).eq target

end
end GSH.Relocation


