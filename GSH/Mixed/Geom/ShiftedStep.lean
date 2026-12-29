module

public import GSH.Mixed.Geom.ShiftedDay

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


theorem _root_.GSH.Bidding.Moved.add {a₃ : PortRef A M V D b Aux g.d}
    (f : Bidding.Moved x a₁ a₂) (g₁ : Bidding.Moved y a₂ a₃) (e : x+y=β) :
    Bidding.Moved β a₁ a₃ := by
  exact ⟨g₁.kind.trans f.kind,g₁.saved.trans f.saved,
    by rw [g₁.output,f.output,Int.add_assoc,e],
    by rw [g₁.left,f.left,Int.add_assoc,e],
    by rw [g₁.right,f.right,Int.add_assoc,e]⟩

theorem _root_.GSH.Bidding.Moved.columns (f : Bidding.Moved x a₁ a₂) :
    ColumnsAt a₀ x a₁.column a₂.column := by
  unfold PortRef.column
  rw [f.kind,f.saved,f.left]
  exact (EqAt.move ..).start _ _


namespace ShiftedDay
variable (h : ShiftedDay F t u u' u₂ u₃ i i' j j' q q' k n m i₂ q₂ fore aft)
include h


theorem first (text : u₃=Journal.erase log) (ready : Attend (F.changed log) i₂)
    (pending : Pending log i₂)
    (gap : Cold.block (F.changed log) i₂<Cold.block (F.changed log) l)
    (end₀ : l<q₂) :
    (F.line u₃).next i₂≤l ∧ Alive (F.line u') ((F.line u').next i) := by
  have pair : (F.line u₃).next i₂≤l ∧ Alive (F.line u₃) ((F.line u₃).next i₂) := by
    rw [text,←(pending.after _).successor (Nat.le_refl i₂)]
    have yes := (blocks_later gap).2
    obtain ⟨live,r,val⟩ := ready
    unfold Cold.block at gap yes
    rw [(F.changed log).visit val live] at gap yes
    have lo := ((F.changed log).lt_label.mp gap).1
    rw [Chart.step_succ,val] at lo yes
    exact ⟨lo,yes.alive⟩
  exact ⟨pair.1,h.transfer h.step (Nat.le_of_lt ((F.line u₃).next_adv _))
    (Nat.le_trans pair.1 (Nat.le_of_lt end₀)) pair.2⟩

end ShiftedDay
end
end GSH.Follow
