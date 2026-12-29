module

public import GSH.Mixed.Geom.ThroughPoint

@[expose] public section

/-! Three actual spellings for an ordinary high transfer.
The attached register's word is u', u is the corresponding donor
completion and t the donor before completion. The displacements
between u and u' start at j' and j respectively. -/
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

structure DayPair (F : Almanac T R s C L Y) (t u u' : Tape A M Y g.d)
    (i i' j j' q q' k : Nat) : Prop where
  old : ThroughPoint F t u q'
  shared : Boundary.Suffix F u u' j' j
  short : L≤80*g.base
  laws : Laws T
  pair : ∃ (W : Control R), ∃ w w' a b o o',
    TwinSuffix T W w w' a b o o' u u' ∧ W.coord w a=j' ∧ W.coord w' b=j
  early : i'≤j'
  space : j+s.δ+200*s.R≤(F.line u').next i
  payment : q'+j=q+j'
  cap : (F.line t).clock s.δ q'≤(F.line t).clock s.δ i'+k*s.δ

namespace DayPair
variable (h : DayPair F t u u' i i' j j' q q' k)
include h

theorem step (text : u'=Journal.erase log) (ready : Attend (F.changed log) i)
    (pending : Pending log i) (lt : Cold.block (F.changed log) i<Cold.block (F.changed log) l) :
    (F.line u').next i≤l := by
  subst u'
  rw [←(pending.after _).successor (Nat.le_refl i)]
  obtain ⟨live,n,yes⟩ := ready
  unfold Cold.block at lt
  rw [(F.changed log).visit yes live] at lt
  have lo := ((F.changed log).lt_label.mp lt).1
  rw [Chart.step_succ,yes] at lo
  exact lo

theorem before (text : u'=Journal.erase log) (ready : Attend (F.changed log) i)
    (pending : Pending log i) (att : Attend (F.changed log) l) (lt : i<l) :
    j+s.δ+200*s.R≤l := by
  have x := h.space
  rw [text,←(pending.after _).successor (Nat.le_refl i)] at x
  exact Nat.le_trans x (Bidding.attend_after ready att lt)

theorem day (yes : Alive (F.line u') (j+n)) (late : s.δ+200*s.R≤n) :
    DaySite F u u' j' j n := by
  have eq : (F.line u).site (j'+n)=(F.line u').site (j+n) := h.shared.shield.site late
  have bound : (F.line u).bound+j=(F.line u').bound+j' := h.shared.shield.stop
  exact ⟨h.shared,h.short,h.laws,h.pair,
    ⟨by have := yes.1;omega,eq.trans yes.2⟩,late⟩

theorem cost (early : i'≤l') (last : l'≤q') :
    Beacon.distance ((F.line t).clock s.δ i') ((F.line t).clock s.δ l') (k*s.δ) := by
  have := h.cap
  have := (F.line t).ordered s.δ early
  have := (F.line t).ordered s.δ last
  unfold Beacon.distance
  omega

end DayPair
end
end GSH.Follow
