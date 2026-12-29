module

public import GSH.Relocation.Span
public import GSH.Relocation.Directs

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

theorem columns {f g h : Future p} (d : ColumnsAt a₀ δ₀ f g) (z : ColumnsAt a₀ ζ g h) :
    ColumnsAt a₀ (δ₀+ζ) f h := by
  unfold ColumnsAt at *
  rw [d]
  have e := congrArg (a₀.channel.table.offer δ₀) z
  rw [Forecast.Table.offer_twice,Forecast.Table.offer_twice,Int.zero_add,Int.add_comm ζ] at e
  exact e

theorem composeRows {f g h : Beacon.Past p} (d : RowsAt a₀ δ₀ f g) (z : RowsAt a₀ ζ g h) :
    RowsAt a₀ (δ₀+ζ) f h := by
  unfold RowsAt at *
  rw [d]
  have e := congrArg (a₀.channel.table.store δ₀) z
  rw [Forecast.Table.store_twice,Forecast.Table.store_twice,Int.zero_add,Int.add_comm ζ] at e
  exact e

namespace Span
variable (e : Span F₀ t₀ v₀ (Journal.erase log) n m i i' q q')
include e

theorem low (known : a₂.Known L (Journal.erase log))
    (ready : Attend (F₀.changed log) i') (pending : Cold.Pending log i')
    (gap : Cold.block (F₀.changed log) i'<Cold.block (F₀.changed log) a₂.output)
    (end₀ : a₂.output<q') :
    ∃ a₁ : PortRef A M V D b Aux g.d, a₁.Known L t₀ ∧
      Alive (F₀.line t₀) ((F₀.line t₀).next i) ∧ (F₀.line t₀).next i≤a₁.output ∧
      a₁.output<q ∧ ColumnsAt a₀ ((m:Int)-n) a₁.column a₂.column := by
  have step : (F₀.line (Journal.erase log)).next i'≤a₂.output := by
    rw [←(pending.after _).successor (Nat.le_refl i')]
    obtain ⟨live,k,yes⟩ := ready
    unfold Cold.block at gap
    rw [(F₀.changed log).visit yes live] at gap
    have lo := ((F₀.changed log).lt_label.mp gap).1
    rw [Chart.step_succ,yes] at lo
    exact lo
  have hit : Alive (F₀.line (Journal.erase log)) ((F₀.line (Journal.erase log)).next i') := by
    rw [←(pending.after _).successor (Nat.le_refl i')]
    have yes := (blocks_later gap).2
    obtain ⟨live,k,visit⟩ := ready
    unfold Cold.block at yes
    rw [(F₀.changed log).visit visit live,Chart.step_succ,visit] at yes
    exact yes.alive
  have left := e.long
  have next := e.next
  have last := e.pay
  have gt : i<(F₀.line t₀).next i := (F₀.line t₀).chart.strict_time (by decide : 0<1) _
  obtain ⟨a₁,p₁,d⟩ := e.past.symm.known known (by omega)
  have := d.output
  refine ⟨a₁,p₁.from_past e.prefix₀.past.symm (by omega),
    e.alive next (by omega) (by omega) hit,by omega,by omega,?_⟩
  exact (MiddleShift.of_moved d.symm.moved).column

end Span

end
end GSH.Relocation
