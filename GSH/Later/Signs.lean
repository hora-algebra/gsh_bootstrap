module

public import GSH.Later.Retain

@[expose] public section

/-! Translation of the actual row and column keys. The high endpoint
uses its own letter position as a fallback when no anchor is available. -/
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
open Incidence Beacon

theorem locations (U : Beacon.Tables p) (e : i+j'=i'+j) :
    EqAt U (j'-j:Int) i i' ∧
    EqAt U (j'-j:Int) (i%U.total) (i'%U.total) := by
  have a : (i:Int)=i'-(j'-j:Int) := by omega
  constructor
  · exact congrArg (fun v => v%U.total) a
  unfold EqAt
  rw [Int.emod_emod,a]
  exact Mix.Residues.congr_sub (Int.emod_emod _ _).symm rfl

variable {G : Board K H Y g.d}

theorem anchor (out : Retains F S G t u i i' j j') (pos : i+j'=i'+j) :
    F.anchor S G t i+j'=F.anchor S G u i'+j := by
  rw [Almanac.anchor,Almanac.anchor,out.both]
  split
  · exact out.first
  exact pos

theorem signs (out : Retains F S G t u i i' j j') (pos : i+j'=i'+j) (U : Beacon.Tables p) :
    RowsAt U (j'-j:Int) (F.highRowAt S G U t i) (F.highRowAt S G U u i') ∧
    ColumnsAt U (j'-j:Int) (F.highColumnAt S G U t i) (F.highColumnAt S G U u i') := by
  unfold Almanac.highRowAt Almanac.highColumnAt
  rw [out.signal]
  exact ⟨(locations U (anchor out pos)).2.row _,(locations U pos).2.column _⟩

theorem direct (out : Retains F S G t u i i' j j') (pos : i+j'=i'+j) (U : Beacon.Tables p) :
    RowsAt U (j'-j:Int) (F.highRow S G t i) (F.highRow S G u i') ∧
    ColumnsAt U (j'-j:Int) (F.highColumn S G t i) (F.highColumn S G u i') := by
  unfold Almanac.highRow Almanac.highColumn
  rw [out.signal]
  exact ⟨(locations U (anchor out pos)).1.row _,(locations U pos).1.column _⟩

end
end GSH.Later
