module

public import GSH.Relocation.Reader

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

structure Witness (F₀ : Almanac T R s C L (Record D M V b Aux))
    (log : Journal A M (Record D M V b Aux) g.d) (H₀ : Bidding.Screen t₀ L)
    (h i' j' m cut' : Nat) (ζ : Int)
    (a₁ c₁ a₂ c₂ : PortRef A M V D b Aux g.d) : Prop where
  target : H₀.ask a₁ c₁
  first : Moved ζ a₂ a₁
  last : Moved ζ c₂ c₁
  seen : ∀ d₀ : PortRef A M V D b Aux g.d, d₀.Known L t₀ → H₀.sees d₀.output →
    ∃ d₁ : PortRef A M V D b Aux g.d, d₁.Known L (Journal.erase log) ∧ Moved ζ d₁ d₀ ∧
      block (F₀.changed log) a₂.output≤block (F₀.changed log) d₁.output+horizon h ∧
      block (F₀.changed log) d₁.output≤block (F₀.changed log) c₂.output+horizon h
  after : H₀.later a₁ c₁ → i'<a₂.output
  before : H₀.earlier a₁ c₁ → c₂.output<i'
  anchor : F₀.Guarded log i' j'
  place : i'≤cut'
  room : m+L≤c₂.output

namespace Witness
variable (e : Witness F₀ log H₀ h i' j' m cut' ζ a₁ c₁ a₂ c₂)
include e

theorem survey
    (past : F₀.Previous (horizon h) log a₂ c₂)
    (future : F₀.Following (horizon h) log a₂ c₂) :
    Screen.check t₀ L H₀.sees a₁ c₁ := by
  intro d g y
  obtain ⟨d₁,dd,step,old,new⟩ := e.seen _ g y
  rw [step.back,step.ahead,e.first.item e.last]
  simp only [Ports.Item.shift,Tables.tests_shift,Tables.past_shift]
  exact ⟨fun lt => past d₁ dd ((step.compare e.first).1.mpr lt) old,
    fun lt => future d₁ dd ((e.last.compare step).1.mpr lt) new⟩

theorem margin (own : a₂.Own c₂ L (Journal.erase log)) (bound : b≤L) :
    (m:Int)≤(a₂.item c₂).goal.finish := by
  rw [(own.pilots F₀.outset).2.1]
  have := e.room
  have := Incidence.span.bounded c₂.saved.y
  unfold PortRef.dest PortRef.right Record.atU
  split <;> omega

end Witness

end
end GSH.Relocation
