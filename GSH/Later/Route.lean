module

public import GSH.Later.Observation

@[expose] public section

/-! A start obtained by looking for a first break translates even
when the test fails and its default value is used. -/
set_option autoImplicit false
namespace GSH.Later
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

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}

namespace After
variable (h : After F t u j j')
include h

theorem transfer (late : 0<n) (v : Survey.Departure T R t (j+n) b q r) :
    Survey.Departure T R u (j'+n) b q (j'+(r-j)) := by
  have := v.size;have := h.full;have := v.last
  refine ⟨by omega,?_,?_,?_,by omega⟩
  · intro i a p
    rw [←h.read (i:=j+(i-j')) (by omega) (by omega)]
    exact v.unmarked _ (by omega) (by omega)
  · intro i a p
    rw [←h.read (i:=j+(i-j')+q) (by omega) (by omega),
      ←h.read (i:=j+(i-j')) (by omega) (by omega)]
    exact v.period _ (by omega) (by omega)
  rw [←h.read (i:=r) (by omega) (by omega),
    ←h.read (i:=r-q) (by omega) (by omega)]
  exact v.endAt

theorem absence (late : 0<n) (no : ¬∃ r, Survey.Departure T R t (j+n) b q r) :
    ¬∃ r, Survey.Departure T R u (j'+n) b q r :=
  fun ⟨_,a⟩ => no ⟨_,h.symm.transfer late a⟩

theorem far (late : 0<n) (b q : Nat) (x : Int) :
    Survey.far (T:=T) (R:=R) b q x t (j+n)+j'=
      Survey.far (T:=T) (R:=R) b q x u (j'+n)+j := by
  by_cases a : ∃ r, Survey.Departure T R t (j+n) b q r
  · obtain ⟨r,p⟩ := a
    rw [Survey.far_at p,Survey.far_at (h.transfer late p)]
    have := p.size
    omega
  rw [Survey.far,Survey.far,dite_eq_right a,dite_eq_right (h.absence late a)]
  omega

theorem route (late : 0<n) (v : Route s g) :
    Survey.path (T:=T) (R:=R) t (j+n) v+j'=
      Survey.path (T:=T) (R:=R) u (j'+n) v+j := by
  unfold Survey.path
  cases v.start
  · dsimp only;omega
  exact h.far late _ _ _

end After
end
end GSH.Later
