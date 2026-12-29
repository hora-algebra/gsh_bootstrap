module

public import GSH.Mixed.Geom.EastRates

@[expose] public section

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


open GSH.Incidence GSH.Beacon
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ t₁ t₂ : Incidence.Program A M V D b Aux g.d}
    {o₀ o₁ : Run A → Prior → Record D M V b Aux}
    {l l' d₀ : Nat} {G : Board K H Y g.d}
    {a₁ a₂ : PortRef A M V D b Aux g.d}
    {w₀ : Journal A M (Record D M V b Aux) g.d}
    {table₀ : Record D M V b Aux → Intervals.Table s S}
variable {u' : Tape A M Y g.d} {log : Journal A M Y g.d}

variable {t₃ t₄ : Incidence.Program A M V D b Aux g.d} {u₂ u₃ : Tape A M Y g.d}
    {fore aft i₂ q₂ m : Nat}

open GSH.Bidding
open Mixed.Cold.PortPack
variable {E₁ : Ledger F₀}


namespace EastTrail
variable (h : EastTrail F₀ t₀ t₁ t₂ t₃ t₄ i' j j' n m k)
include h


theorem future (text : t₄=Journal.erase w₀)
    (known : a₂.Known L (Journal.erase w₀)) (after : m<a₂.output)
    (fee : PortPack.close F₀ w₀ k m (a₂.atSlot s)) :
    ∃ a₁, PortPack.low F₀ t₀ k i' a₁ ∧ EAt a₀ ((j:Int)-j'+m-n) a₁.ahead a₂.ahead ∧
      ColumnsAt a₀ ((j:Int)-j'+m-n) a₁.column a₂.column := by
  rw [←text] at known
  obtain ⟨a,h₁,e⟩ := h.change.symm.known known after
  have := e.output
  have bound : (F₀.line t₄).clock s.δ a₂.output≤
      (F₀.line t₄).clock s.δ m+radius k*s.δ+100*s.δ := by
    rw [text]
    have top := fee.2
    unfold pay PortRef.atSlot at top
    have := (F₀.line (Journal.erase w₀)).at_most s.δ (Nat.sub_le a₂.output (100*s.δ))
    omega
  obtain ⟨inside,price⟩ := h.inner e.output.symm (by omega) bound
  have actual := h₁.from_smooth (inside.past.symm.smooth R.letter) (by omega)
  obtain ⟨z,same,late⟩ := h.low _ actual (by omega)
  have pos : a.output+j'=z.output+j := by have := same.moved.output;omega
  obtain ⟨outside,bill⟩ := h.outer pos (Nat.le_of_lt late) price
  have yes := same.seen'.from_smooth (outside.past.symm.smooth R.letter) (by omega)
  have move := same.moved.symm.add e.symm.moved
    (show _=(j:Int)-j'+m-n by omega)
  refine ⟨z,⟨yes,h.marks_fee (Nat.le_of_lt late) bill⟩,?_,move.columns⟩
  unfold PortRef.ahead
  rw [move.kind,move.saved,move.left]
  exact (EqAt.move ..).ahead _ _

end EastTrail
end
end GSH.Follow
