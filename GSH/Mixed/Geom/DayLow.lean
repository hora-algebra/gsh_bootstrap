module

public import GSH.Mixed.Geom.DayHigh
public import GSH.Mixed.Geom.RoleSigns

@[expose] public section

/-! Low slots strictly beyond the sender's block are anchored to
fully transmitted panels of the completed donor, then recalled
from the original donor by their output positions. -/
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

namespace DayPair
variable (h : DayPair F t u u' i i' j j' q q' k)
include h

theorem next_live (text : u'=Journal.erase log) (ready : Attend (F.changed log) i)
    (pending : Pending log i) (lt : Cold.block (F.changed log) i<Cold.block (F.changed log) l) :
    Alive (F.line u') ((F.line u').next i) := by
  subst u'
  rw [←(pending.after _).successor (Nat.le_refl i)]
  have yes := (blocks_later lt).2
  obtain ⟨live,n,visit⟩ := ready
  unfold Cold.block at yes
  rw [(F.changed log).visit visit live,Chart.step_succ,visit] at yes
  exact yes.alive

end DayPair

namespace DayPair
variable (h : DayPair F₀ t₀ t₁ t₂ i i' j j' q q' k)
include h
theorem low (text : t₂=Journal.erase w₀) (ready : Attend (F₀.changed w₀) i)
    (pending : Pending w₀ i) (known : a₂.Known L t₂)
    (gap : Cold.block (F₀.changed w₀) i<Cold.block (F₀.changed w₀) a₂.output)
    (end₀ : a₂.output<q) :
    ∃ a₁ : PortRef A M V D b Aux g.d, a₁.Known L t₀ ∧ i'<a₁.atSlot s ∧
      a₁.output<q' ∧ a₁.output+j=a₂.output+j' ∧
      Beacon.distance ((F₀.line t₀).clock s.δ i') (Bidding.bill F₀ t₀ a₁.output) (k*s.δ) ∧
      ColumnsAt a₀ ((j:Int)-j') a₁.column a₂.column := by
  have le := h.step text ready pending gap
  have good := h.next_live text ready pending gap
  obtain ⟨W,w,w',a,a',o,o',p,rfl,rfl⟩ := h.pair
  obtain ⟨U,act,non,rfl⟩ := Panel.at_ref p.right.text h.short F₀.length_pos known
  have future := GSH.Follow.strict (F:=F₀) h.shared.hb act good.2 good.1
    (a:=a') h.space (by rw [U.ref_positions.2] at le;omega)
  obtain ⟨Z,wit,same⟩ := p.symm.panels act future
  have active : Z.frame.kind≠.passive := by rw [←same.bits];exact non
  have cmp := GSH.Bidding.observedAs h.short F₀.length_pos same.symm active
  have shift := MiddleShift.of_moved cmp.moved
  have early := Bidding.strict_slot (a:=Z.ref) (K:=W) (word:=w) (right:=a) (data:=o)
      ⟨Z,wit,active,same.firm.symm.strict,rfl⟩ h.short h.shared.ha F₀
  have lo : i'<Z.ref.atSlot s := by have:=h.early;have:=F₀.space.facts;unfold PortRef.atSlot;omega
  have late : Z.ref.output<q' := by have:=h.payment;have:=shift.output;omega
  have yes := cmp.seen.from_smooth (h.old.past.symm.smooth R.letter) (by omega : Z.ref.output<q'+1)
  exact ⟨Z.ref,yes,lo,late,shift.output,h.cost (Nat.le_of_lt lo)
    (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_lt late)),shift.column⟩

end DayPair
end
end GSH.Follow

