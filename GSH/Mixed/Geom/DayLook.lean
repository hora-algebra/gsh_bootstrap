module

public import GSH.Mixed.Geom.DayStep

@[expose] public section

/-! Blocked and raw readings at a later break following a real visit. -/
set_option autoImplicit false
namespace GSH.Follow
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
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}

namespace DaySite
variable (h : DaySite F t u j j' n)
include h

theorem read (early : j<i) (pos : i+j'=i'+j) :
    observed T R t i=observed T R u i' := by
  have := h.seen (i-j) (by omega)
  rwa [show j+(i-j)=i by omega,show j'+(i-j)=i' by omega] at this

theorem bare (early : j≤x) (pos : x+j'=x'+j) :
    Survey.bare F t x=Survey.bare F u x' := by
  have := h.full
  have eq : x≤headAt t ↔ x'≤headAt u := by omega
  unfold Survey.bare
  simp only [eq]
  split
  · have := F.P.nonnegative
    have v := h.toSuffix.grid (x:=x) (by omega)
    rw [show x'=x+(j'-(j:Int)) by omega,top_move _ v]
    omega
  rfl

theorem raw (delay : s.δ+200*s.R≤r) (thin : rad≤50000000*s.R) :
    Survey.rawWindow (T:=T) (R:=R) rad t (j+r)=Survey.rawWindow (T:=T) (R:=R) rad u (j'+r) := by
  apply Survey.restrict_eq
  intro x l a
  have := F.space.large;have := F.space.facts
  exact h.read (by omega) (by omega)

theorem pocket (delay : s.δ+200*s.R≤r) (thin : rad≤50000000*s.R) :
    Survey.pocket F rad t (j+r)=Survey.pocket F rad u (j'+r) := by
  unfold Survey.pocket
  rw [h.raw delay thin]
  congr 1
  apply Survey.restrict_eq
  intro x l a
  have := F.space.large
  exact h.bare (by omega) (by omega)

theorem blocked (ahead : n≤r)
    (a : Survey.blocked F t (j+r)) : Survey.blocked F u (j'+r) := by
  obtain ⟨k,_,active,lo,hi⟩ := a
  have := F.space.large;have := F.space.room
  have := h.delay;have := F.space.facts
  refine ⟨j'+(k-j),h.hb,h.required (by omega) (by omega) active,by omega,by omega⟩

theorem allowed (ahead : n≤r) (delay : s.δ+200*s.R≤r) (thin : rad≤50000000*s.R) :
    Survey.allowed F rad t (j+r)=Survey.allowed F rad u (j'+r) := by
  have a : Survey.blocked F t (j+r) ↔ Survey.blocked F u (j'+r) :=
    ⟨h.blocked ahead,h.symm.blocked ahead⟩
  rw [Survey.allowed,Survey.allowed,a,h.pocket delay thin]

end DaySite
end
end GSH.Follow
