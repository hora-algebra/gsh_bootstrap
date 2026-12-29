module

public import GSH.Rightward.Reading

@[expose] public section

/-! Ordinary receivers can exclude the same long powers, same small
powers and same nearby right markers after translation. -/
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

theorem wide_read (fit : Fits F B) {m : Int} (le : m≤P.pad) (ρ : Pitch π) :
    m+ρ.q*(40*N.s.C)≤extent g B := by
  have := ρ.pos;have := ρ.size;have := fit.scale
  have e := Int.mul_le_mul_of_nonneg_left
    (show 40*N.s.C≤40*(N.s.C.toNat:Int) by omega) (Int.le_of_lt ρ.pos)
  rw [Int.mul_comm ρ.q (40*(N.s.C.toNat:Int))] at e
  have k := Int.mul_le_mul_of_nonneg_left (show ρ.q≤(g.d:Int) by omega)
    (show 0≤40*(N.s.C.toNat:Int) by omega)
  unfold extent
  simp only [Int.natCast_add,Int.natCast_mul,show ((40:Nat):Int)=40 by decide]
  omega

namespace Window
variable (h : Window F B t u j j')
include h

theorem literal (off : 0≤x) (ends : x+len≤extent g B)
    (a : Circuit.literal (line R.letter (letters t)) (aliveAt t) (j+x) len ρ f) :
    Circuit.literal (line R.letter (letters u)) (aliveAt u) (j'+x) len ρ
      (shift f ((j:Int)-j')) := by
  refine ⟨shifted_least a.1 _,?_,?_⟩
  · intro i lo hi
    exact (h.word (x:=j-(j':Int)+i) (x':=i) (by omega) (by omega) (by omega)).symm.trans
      (a.2.1 _ (by omega) (by omega))
  intro i lo hi
  exact (h.live (x:=j-(j':Int)+i) (x':=i) (by omega) (by omega) (by omega)).mp
    (a.2.2 _ (by omega) (by omega))

theorem openAt (limit : Limited T R B u j')
    (yes : B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) j) :
    B.Open (line R.letter (letters u)) (plainAt T R u) (aliveAt u) j' := by
  refine ⟨?_,?_,h.ban limit yes.ban⟩
  · rintro ⟨x,ρ,f,lo,hi,hit⟩
    exact yes.huge ⟨x,ρ,_,lo,hi,h.symm.literal lo (wide_read h.fit hi ρ) hit⟩
  rintro ⟨ρ,f,small,hit⟩
  have := ample h.fit;have := B.high;have := B.wide;have := S.F.toFrame.positive
  have h' := h.symm.literal (x:=0) (len:=100*B.Ys) (ρ:=ρ) (f:=f) (by omega)
    (by omega) (by rw [Int.add_zero];exact hit)
  rw [Int.add_zero] at h'
  exact yes.tiny ⟨ρ,_,small,h'⟩

theorem reject (a : γ.reject π.d x (line R.letter (letters t)) j) :
    γ.reject π.d x (line R.letter (letters u)) j' := by
  intro z next quick
  have := h.fit.scale
  have margin : π.d+γ.k≤extent g B := by unfold extent;omega
  have good : Same j' (j'+(extent g B:Int)) (shift (line R.letter (letters t)) ((j:Int)-j'))
      (line R.letter (letters u)) :=
    fun i l r => h.word (x:=j-(j':Int)+i) (x':=i) (by omega) (by omega) (by omega)
  have seen := GSH.Mix.Terminal.actual_next γ.future next good (by omega)
  have old := γ.after seen (v:=(j:Int)) (by omega)
  have result := a _ old (by omega)
  rwa [show (j:Int)-j'+z-j=z-j' by omega] at result

theorem quiet (limit : Limited T R B u j') (a : Departing.Quiet F B t j h₀) :
    Departing.Quiet F B u j' h₀ :=
  ⟨h.openAt limit a.1,h.reject a.2.1,a.2.2⟩

end Window
end
end GSH.Rightward
