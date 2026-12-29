module

public import GSH.Rejoin.Fixed
public import GSH.Rejoin.Standby

@[expose] public section

/-! One bit is prescribed before choosing a backup position.
An inner label need not by itself force the earlier onset. -/
set_option autoImplicit false
namespace GSH.Rejoin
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


def bit (S : Station K P) (R : Raw A g) (t : Tape A M Y g.d) (i r q : Nat)
    (f : High.Line A) := decide (Periods.Permit S t R i r q f)

theorem splitAt (low : j≤r) (clean : CleanRun T R t j r q f) :
    Periods.Permit S t R i r q f ↔ Periods.Permit S t R i j q f := by
  apply and_congr_left
  intro _
  refine ⟨fun v => v.sub (Nat.le_refl _) low,fun v => ⟨v.least,v.small,?_⟩⟩
  intro k l h
  rcases Nat.lt_or_ge k j with e|e
  · exact v.read k l e
  exact clean.read k e h

theorem atStart (ok : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
    j (10*B.Ys) ρ f r) (fit : Fits F B) (eq : (q:Int)=ρ.q) :
    bit S R t i r q f=bit S R t i j q f := by
  have := B.wide;have := B.size;have := ρ.pos;have := ρ.size
  have := fit.scale;have := ok.long
  have run := Startup.reading ok eq.symm (by omega) (by omega)
  unfold bit
  rw [splitAt (by omega) run.run]

structure Declares (C₀ : Necklaces.Equipment S D γ.Q) (R : Raw A g)
    (t : Tape A M Y g.d) (i j q : Nat) (f : High.Line A) (h₀ : S.tag) : Prop where
  value : sentBit C₀ h₀=bit S R t i j q f
  legal : sentBit C₀ h₀=true → (S.F.info h₀).1≠.outer

theorem declare (fit : Fits F B)
    (ok : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      j (10*B.Ys) ρ f r)
    (eq : (q:Int)=ρ.q) (shape : S.Shape (Periods.localLine R t i) β family)
    (mode : Circuit.format S family (line R.letter (letters t)) f i (S.F.info h₀).1 ρ.q x)
    (value : sentBit C₀ h₀=bit S R t i r q f) :
    Declares C₀ R t i j q f h₀ := by
  refine ⟨value.trans (atStart ok fit eq),fun h => ?_⟩
  rw [value,bit,decide_eq_true_eq] at h
  have yes := (Startup.criterion shape).mp h.2
  rcases mode with ⟨_,m,_⟩|⟨b,_⟩
  · simp [m]
  exact (b yes).elim

namespace Declares
variable (claim : Declares C₀ R t i j q f h₀)
include claim

theorem replies (a₁ : Finding F B t i r q f c)
    (run : CleanRun T R t j r q f) (le : j≤r) :
    (reply F B t i r c).extra=true ↔
      (reply F B t i r c).informed=true ∧ sentBit C₀ h₀=true := by
  rw [a₁.known,a₁.gate,splitAt le run,claim.value,bit,decide_eq_true_eq]

theorem inner (a₁ : Finding F B t i r q f c)
    (low : j≤r)
    (extra : (reply F B t i r c).extra=true) :
    (S.F.info h₀).1≠.outer := by
  have v := (a₁.gate.mp extra).2
  exact claim.legal (by rw [claim.value,bit,decide_eq_true_eq];exact ⟨v.1.sub (Nat.le_refl _) low,v.2⟩)

end Declares

end
end GSH.Rejoin
