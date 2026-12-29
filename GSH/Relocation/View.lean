module

public import GSH.Relocation.Gather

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

theorem shown_left (axis : Axis F₀ t₀ miss i j) (adj : j+m=j'+n)
    (r : Int) (v : shown (F₀.line (Journal.erase log)) s.δ h j' r) :
    shown (F₀.line t₀) s.δ h j (r+((n:Int)-m)) := by
  obtain ⟨z,rfl,le,active,cost⟩ := v
  have lo := e.size
  have first := axis.first
  have soon := axis.soon
  unfold clockAt at soon
  have cap := Nat.mul_le_mul_right s.δ
    (show 200+short h≤spread h+2000+200 by have := Bidding.scale h;omega)
  rw [Nat.add_mul] at cap
  have y : j≤x := by
    apply Nat.le_of_not_gt
    intro no
    have := (F₀.line t₀).ordered s.δ (Nat.le_of_lt no)
    have := e.far
    omega
  have c := e.rate adj (by omega) y
  have before : z<x' := by
    apply Nat.lt_of_not_ge
    intro no
    have := (F₀.line (Journal.erase log)).ordered s.δ no
    have := e.high
    omega
  let z₀ := z+n-m
  have := e.endAt
  have step : z₀+m=z+n := by unfold z₀;omega
  have lt : z₀<x := by omega
  have early : n+2*s.δ≤z₀ := by omega
  have site : (F₀.line t₀).site z₀=(F₀.line (Journal.erase log)).site z :=
    (e.exposed.same _ (Nat.le_of_lt lt)).trans (e.late.site step early)
  have := e.rate step early (Nat.le_of_lt lt)
  exact ⟨z₀,by omega,by omega,⟨Nat.lt_trans lt e.exposed.live,site.trans active.2⟩,by omega⟩

end Strip

end
end GSH.Relocation
