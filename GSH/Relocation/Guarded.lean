module

public import GSH.Relocation.Beam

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

namespace Strip
variable (e : Strip F₀ t₀ v₀ (Journal.erase log) n m i i' x x' (spread h+2000))
include e

theorem guarded (debt : Unpaid F₀ log r₀ i' (horizon h))
    (old : i<F₀.stop t₀) (atJ : Alive (F₀.line t₀) j)
    (seen : j≤(F₀.line t₀).next i) (ahead : i+s.δ+250*s.R≤j)
    (pos : j+m=j'+n) : F₀.Guarded log i' j' := by
  have delay := e.size
  have step := (F₀.measured _ e.old).cost_high old
  have reach : (F₀.line t₀).next i<x := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F₀.line t₀).ordered s.δ no
    have paid := e.far
    rw [Nat.add_mul] at paid
    omega
  have low : n+2*s.δ≤j := by omega
  have room := Nat.le_of_lt (Nat.lt_of_le_of_lt seen reach)
  have identical : (F₀.line t₀).next i=(F₀.line v₀).next i :=
    (e.exposed.next (Or.inl rfl)).eq (Nat.le_of_lt reach)
  have visit : Alive (F₀.changed log) j' :=
    ⟨(e.late.live pos).mp (Nat.lt_of_le_of_lt room e.exposed.other),
     (e.late.site pos low).symm.trans ((e.exposed.same j room).symm.trans atJ.2)⟩
  have := e.pos
  refine ⟨visit,by omega,?_⟩
  rw [Almanac.changed,(debt.pending.after _).successor debt.starts]
  have := e.late.next e.pos delay
  omega

end Strip

end
end GSH.Relocation
