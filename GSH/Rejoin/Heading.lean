module

public import GSH.Rejoin.Discharge

@[expose] public section

/-! Recover the physical scalar at a left occurrence using
only the right receiver and the local grid. -/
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


theorem pitch (fit : Fits F B) (ok : F.highOK S t i) (move : Spins F B t i e) :
    (F.zeta t i:Int)=Circuit.piece S (F.grid t) (i+e*B.step) := by
  rw [fit.site (F.inside ok.1 ok.2.1.1)]
  apply Eq.symm
  apply distance_move
  have := S.F.toFrame.positive
  have := fit.reach
  exact move _ (by omega) (by omega)

theorem Facing.receives (a₁ : Facing F B t i j h₀ β y e)
    (fit : Fits F B) (ok : F.highOK S t i)
    (right : S.F.R h₀ y) (tail : (F.zeta t i:Int)=P.D-1 → S.F.tail h₀=true) :
    Circuit.Receiver S (F.grid t) j h₀ y := by
  have eq := pitch fit ok a₁.move
  refine Circuit.Receiver.intended (fit.valid t) a₁.left right
    (x:=i+e*B.step) (by have := a₁.cut;omega) (a₁.sum.trans eq) ?_
  exact fun h => tail (eq.trans (Circuit.finalPosition S h))

theorem faces (fit : Fits F B) (ok : F.highOK S t i)
    (left : S.F.L h₀ β) (cut : (j:Int)=i+β+e*B.step) (move : Spins F B t i e)
    (seen : Circuit.Receiver S (F.grid t) j h₀ y) : Facing F B t i j h₀ β y e :=
  ⟨left,(Circuit.Receiver.agree (fit.valid t) seen left
    (x:=i+e*B.step) (by omega)).symm.trans (pitch fit ok move).symm,cut,move⟩

theorem level (fit : Fits F B) (ok : F.highOK S t i)
    (left : S.F.L h₀ (j-i:Int))
    (seen : Circuit.Receiver S (F.grid t) j h₀ y) :
    Facing F B t i j h₀ (j-i:Int) y 0 :=
  faces fit ok left (by simp;omega) (still F B t i) seen

end
end GSH.Rejoin
