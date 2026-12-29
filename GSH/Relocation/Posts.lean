module

public import GSH.Relocation.Prices
public import GSH.Relocation.Refute
public import GSH.Mixed.Geom.RoleKnown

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
variable (e : Strip F₀ t₀ v₀ u₀ n m i i' x x' k)
include e

theorem forward (p₁ : a₁.Known L t₀) (at₁ : within F₀ t₀ i k a₁.output) :
    ∃ a₂ : PortRef A M V D b Aux g.d, a₂.Known L u₀ ∧ a₁.Shift a₂ n m ∧
      within F₀ u₀ i' k a₂.output := by
  have pos : 0<s.δ := by have := F₀.space.facts;omega
  obtain ⟨lo,hi⟩ := inside e.early e.far pos at₁
  have ve := p₁.from_past e.clip hi
  obtain ⟨a₂,at₂,d⟩ := e.late.known ve (by omega)
  exact ⟨a₂,at₂,d,(e.money d.output lo (Nat.le_of_lt hi) _).mp at₁⟩

theorem backward (p₂ : a₂.Known L u₀) (l : z≤k) (at₂ : within F₀ u₀ i' z a₂.output) :
    m+L≤a₂.output ∧
    ∃ a₁ : PortRef A M V D b Aux g.d, a₁.Known L t₀ ∧ a₂.Shift a₁ m n ∧
      within F₀ t₀ i z a₁.output := by
  have pos : 0<s.δ := by have := F₀.space.facts;omega
  have low := Nat.mul_le_mul_right s.δ (Nat.add_le_add_right l 200)
  have start := e.small
  have high := e.high
  obtain ⟨lo,hi⟩ := inside (k:=z) (P:=F₀.line u₀) (i:=i') (n:=m) (x:=x')
    (by omega) (by omega) pos at₂
  have earlier : m<a₂.output := by omega
  have left := e.late.symm.start p₂ earlier
  obtain ⟨a₁,seen,d⟩ := e.late.symm.known p₂ earlier
  have := d.output
  have := e.endAt
  have one := p₂.long
  exact ⟨by omega,a₁,seen.from_past e.clip.symm (by omega),d,
    (e.money d.output.symm (by omega) (by omega) _).mpr at₂⟩

end Strip

end
end GSH.Relocation
