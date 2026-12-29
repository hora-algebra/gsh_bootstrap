module

public import GSH.Rightward.Sight
public import GSH.Mixed.Geom.MemorySpan

@[expose] public section

/-! The high suffix can come from a fresh continuation of the same arm.
This may change the length of the word and all later marker data. -/
set_option autoImplicit false
namespace GSH.Rightward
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
variable {len x₁' x₂' z₁' z₂' : Int}

theorem initial (fit : Fits F B) (safe : Protected R t u j (Trial.reach g))
    (ha : WellFormed L t) (hb : WellFormed L u)
    (room : viewedSpace s g C (extent g B)) (off : 5*S.F.N≤j) :
    Window F B t u j j := by
  have := g.positive
  have limit : extent g B+20*g.d≤Trial.reach g := by unfold viewedSpace at room;omega
  refine window fit ?_ ?_ ?_ ?_
  · intro x x' lo hi pos
    have a := congrArg Prod.fst (safe.past.observed T R (i:=x.toNat) (by omega))
    change (Tape.signal T R.letter t _).1=(Tape.signal T R.letter u _).1 at a
    rw [signal_label,signal_label,Int.toNat_of_nonneg (by omega)] at a
    rwa [show x'=x by omega]
  · intro x x' lo hi pos
    have := safe.past.lengths
    unfold aliveAt headAt
    omega
  · intro x x' lo hi pos
    rw [show x'=x by omega,plainAt,plainAt,safe.past.observed T R (by omega)]
  intro x lo hi
  have c := safe.grid (W:=F) ha hb room (i:=x.toNat) (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at c
  simp [Tile.move,c]

namespace Window
variable (h : Window F B t u j j')
include h

theorem exam (stage : Stage F B W) (limit : Limited T R B u j')
    (read : B.exam (line R.letter (letters t)) (plainAt T R t) (F.grid t) j h₀) :
    B.exam (line R.letter (letters u)) (plainAt T R u) (F.grid u) j' h₀ := by
  intro ρ f ω see
  have := stage.interval;have := stage.lag;have := B.high;have := S.F.toFrame.positive
  have := B.wide;have := ρ.size
  have short := limit (by omega) (by omega) (by omega) see
  have := Circuit.Sight.long see
  let r := ω+j-(j':Int)
  have got := h.symm.sight limit (by omega) (by omega) (by omega) see
    (x':=j+S.F.N+B.reach) (z₁:=r) (by omega) (by unfold r;omega)
  obtain ⟨colors,inspect⟩ := read _ _ _ got
  have pos : r+j'=ω+j := by unfold r;omega
  rw [show r-j=ω-j' by omega] at colors
  have back := h.inspection (by omega) (by omega) pos inspect
  have eq : shift (shift f (j'-(j:Int))) ((j:Int)-j')=f := by
    funext a;unfold shift;congr 1;omega
  rw [eq] at back
  exact ⟨colors,back⟩

theorem ban (limit : Limited T R B u j')
    (read : B.restriction (line R.letter (letters t)) (plainAt T R t) (Circuit.threshold S) j) :
    B.restriction (line R.letter (letters u)) (plainAt T R u) (Circuit.threshold S) j' := by
  intro ρ f ω small half see
  have := S.width_bounds;have := B.high;have := B.wide;have := ρ.size
  unfold Circuit.threshold at see
  have got := h.symm.sight limit (by omega) (by omega) (by omega) see
    (x':=j+Circuit.threshold S) (z₁:=ω+j-(j':Int)) (by unfold Circuit.threshold;omega) (by omega)
  have r := read _ _ _ small (by omega) got
  rwa [show ω+j-(j':Int)-j=ω-j' by omega] at r

end Window
end
end GSH.Rightward
