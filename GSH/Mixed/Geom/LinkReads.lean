module

public import GSH.Mixed.Geom.LinkRetains
public import GSH.Joining.Span

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {m L i j q r k z n : Nat} {F : Almanac T R s C L Y}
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


theorem chargeStep (wf : WellFormed L t) (live : i<(F.line t).bound)
    (late : j≤(F.line t).next i) (edge : Joining.Short F t j k 447) :
    (F.line t).clock s.δ (j+k) ≤ (F.line t).clock s.δ i+547*s.δ := by
  have := (F.measured _ wf).cost_high live
  have := (F.line t).ordered s.δ late
  unfold Joining.Short at edge
  omega


namespace Link
variable (d : Link F t v u n m i i' fore aft)
include d


theorem reads (lo : 1202≤fore) (hi : 1200≤aft)
    (after : i≤j) (adj : j+m=j'+n) (live : i'<(F.line u).bound)
    (late : j'≤(F.line u).next i') (edge : Joining.Short F u j' k 447)
    (short : z≤k) :
    observed T R t (j+z)=observed T R u (j'+z) := by
  obtain ⟨x,x',h⟩ := d.strip (k:=1000) lo hi
  have pos := d.pos
  have range := chargeStep d.past.new live late edge
  have := (F.line u).ordered s.δ (Nat.add_le_add_left short j')
  obtain ⟨eq,_,early,cost⟩ := h.inRange (j':=j'+z) (by omega) (by omega)
  rw [show Lanes.move n m (j'+z)=j+z by omega] at early cost
  have a := h.far;have b := h.size;have := F.space.facts;have := F.space.large
  have wait := (F.line t).at_most s.δ (Nat.le_add_right (j+z) (10*g.d))
  have before : j+z+10*g.d<x := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F.line t).ordered s.δ no
    omega
  exact (h.clip.observed T R before).trans (d.past.past (by omega) (by omega))

end Link
end
end GSH.Relocation


