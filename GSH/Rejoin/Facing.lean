module

public import GSH.Rejoin.Later

@[expose] public section

/-! Comparisons of source and target windows in the two copies. -/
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
  {β x₁ x₂ : Int} {h : High.Line A} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}


structure Facing (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (t : Tape A M Y g.d) (i j : Nat) (h₀ : S.tag) (β y e : Int) : Prop where
  left : S.F.L h₀ β
  sum : β+y=F.zeta t i
  cut : (j:Int)=i+β+e*B.step
  move : Spins F B t i e

namespace Facing
variable (a₀' : Facing F B t i j h₀ β y e)
include a₀'

theorem width : 0<β ∧ 1000*β<S.F.N := S.B.leftShort a₀'.left

theorem offset : (j:Int)+y=(F.chart t).scalar i+e*B.step := by
  have := a₀'.cut
  have := a₀'.sum
  have := scalar F t i
  omega

theorem header (a₁ : Finding F B t i r q f c)
    (area : Terminal.center S (F.zeta t i) x ∨ x=B.reach) :
    (reply F B t i r c).head x=Circuit.piece S (F.grid t) (j+y+x) := by
  have m := a₁.fits.digit t i
  have h : Circuit.window S B.reach x := area.imp (Circuit.bounded m) id
  rw [a₁.head h]
  have e₀ := a₀'.cut
  have e₁ := a₀'.sum
  have far := a₁.fits.reach
  have lim := S.F.toFrame.positive
  have eq := a₀'.move ((i:Int)+F.zeta t i+x)
  rw [show (j:Int)+y+x=i+(F.zeta t i:Int)+x+e*B.step by omega]
  apply Eq.symm
  apply distance_move
  apply eq
  all_goals
    have := m.1;have := m.2
    rcases area with n₀|n₀
    · have := Terminal.diameter n₀ (Terminal.centered S (F.zeta t i));omega
    · omega

theorem relative (size : Stage F B W) (a₁ : Finding F B t i r q f c)
    (a₂ : Finding F B u i' r' q f' c')
    (a₀'' : Facing F B u i' j' h₀ β' y e') (right : S.F.R h₀ y)
    (sides : Boundary.Suffix F t u j j')
    (area : Terminal.center S (F.zeta t i) x ∨ x=B.reach) :
    (reply F B t i r c).head x=(reply F B u i' r' c').head x := by
  have test : S.B.top (F.zeta t i)=S.B.top (F.zeta u i') := by
    rw [←a₀'.sum,←a₀''.sum]
    exact S.B.fixedTop a₀'.left a₀''.left right
  have area' : Terminal.center S (F.zeta u i') x ∨ x=B.reach := by
    unfold Terminal.center at *
    rwa [←test]
  rw [a₀'.header a₁ area,a₀''.header a₂ area']
  apply distance sides _ (by omega)
  have := size.delay
  have := size.reach
  have := a₀'.width
  have := a₀'.sum
  have m := (size.digit t i).1
  rcases area with n₀ | n₀
  · have := Terminal.diameter n₀ (Terminal.centered S (F.zeta t i));omega
  · omega

end Facing

end
end GSH.Rejoin
