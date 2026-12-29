module

public import GSH.Mixed.Geom.FirstPaid
public import GSH.Relocation.Steps
public import GSH.Later.Agreement

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {m L i j q r k z n : Nat} {F : Almanac T R s C L Y}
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



variable {v v' : Tape A M Y g.d}
    {x₀ x₁ n₀ m₀ n₁' m₁ n₃ m₃ p₃ a₃ k₃ j₃ q₃ j₄ fore aft fore' aft' : Nat}
    {G : Board K H Y g.d} 


namespace Link
variable (d : Link F t v u n m i i' fore aft)
include d


set_option maxHeartbeats 1500000 in
theorem keeps (fit : Fits F B) (laws : Laws T)
    (lo : k+202≤fore) (hi : k+200≤aft)
    (after : i'≤q') (live : (F.line u).site q')
    (near : (F.line u).clock s.δ q'≤(F.line u).clock s.δ i'+k*s.δ)
    (table : Y → Intervals.Table s S) (ν : Int) :
    ∃ q, i≤q ∧ q+m=q'+n ∧ Retains F S (desk F B table ν) t u q q' n m := by
  obtain ⟨x,x',h⟩ := d.strip lo hi
  obtain ⟨eq,early,past,cost⟩ := h.inRange after near
  have alive : Alive (F.line t) (Lanes.move n m q') :=
    ⟨Nat.lt_of_le_of_lt past h.exposed.live,
      (h.exposed.same _ past).trans ((d.past.site eq early).trans live)⟩
  have point := d.pos
  have dist := d.long (show 12≤fore by omega)
  have far := h.far
  rw [Nat.add_mul] at far
  have a := clipped fit laws d.old d.past.old h.clip h.exposed alive (by omega) table ν
  have b := d.past.retains eq (by omega) B table ν
  have := a.time;have := a.first;have := b.time;have := b.first
  exact ⟨_,by omega,eq,a.sum.trans b.sum,a.signal.trans b.signal,a.amount.trans b.amount,
    by omega,by omega,a.both.trans b.both⟩

theorem here (fit : Fits F B) (laws : Laws T)
    (lo : 202≤fore) (hi : 200≤aft) (live : (F.line u).site i')
    (table : Y → Intervals.Table s S) (ν : Int) :
    Retains F S (desk F B table ν) t u i i' n m := by
  obtain ⟨q,_,eq,a⟩ := d.keeps fit laws (k:=0) lo hi (Nat.le_refl _) live
    (Nat.le_add_right ..) table ν
  have id : i=q := by have := d.pos;omega
  rwa [id]

end Link
end
end GSH.Relocation


