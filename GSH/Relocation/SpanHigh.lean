module

public import GSH.Relocation.SpanLow
public import GSH.Later.Signs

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

open Terminal Startup
variable {J I Z : Type} {c₀ : Nat}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N}
    {ν : Int} {table₀ : Record D M V b Aux → GSH.Intervals.Table s S}

namespace Span
variable (e : Span F₀ t₀ v₀ (Journal.erase log) n m i i' q q')
include e

theorem high (prompt : F₀.Prompt S (desk F₀ B table₀ ν))
    (ready : Attend (F₀.changed log) i') (pending : Cold.Pending log i')
    (att : Attend (F₀.changed log) j') (lt : i'<j') (end₀ : j'<q') :
    ∃ j, Alive (F₀.line t₀) j ∧ (F₀.line t₀).next i≤j ∧ j<q ∧
      ColumnsAt a₀ ((m:Int)-n) (F₀.highColumnAt S (desk F₀ B table₀ ν) a₀ t₀ j)
        (F₀.highColumnAt S (desk F₀ B table₀ ν) a₀ (Journal.erase log) j') := by
  have step : (F₀.line (Journal.erase log)).next i'≤j' := by
    rw [←(pending.after _).successor (Nat.le_refl i')]
    exact Bidding.attend_after ready att lt
  have left := e.long
  have next := e.next
  have last := e.pay
  have gt : i<(F₀.line t₀).next i := (F₀.line t₀).chart.strict_time (by decide : 0<1) _
  let j := j'+n-m
  have eq : j+m=j'+n := by unfold j;omega
  have lo : n+12*s.δ≤j := by omega
  have live : Alive (F₀.line v₀) j :=
    ⟨(e.past.live eq).mpr att.alive.1,(e.past.site eq (by omega)).trans att.alive.2⟩
  obtain ⟨ok,d⟩ := e.prefix₀.steady prompt (by omega) live
  have ref := (Later.signs (e.past.retains eq lo B table₀ ν) eq a₀).2
  refine ⟨j,ok,by omega,by omega,?_⟩
  unfold Almanac.highColumnAt at ref ⊢
  rwa [d]

end Span

end
end GSH.Relocation
