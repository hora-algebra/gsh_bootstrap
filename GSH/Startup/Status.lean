module

public import GSH.Startup.Docket

@[expose] public section

set_option autoImplicit false
namespace GSH.Startup
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey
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

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem departure : Survey.Departure T R t i (probe F B t i) q r :=
  a₁.hit.run.departure rfl

theorem margin : r+100000000*s.R≤headAt t := by
  have h := a₁.atSite
  have e := a₁.departure.margin (a₁.fits.early t i) a₁.hit.run.positive a₁.hit.run.run.small h
  exact Nat.le_trans e (F.inside h.1 h.2.2.2.1)

theorem known : (reply F B t i r c).informed=true ↔ index F B t i r q≠none := by
  change c.file.entry.isSome=true ↔ _
  rw [a₁.entry,Option.isSome_iff_ne_none]

theorem gate : (reply F B t i r c).extra=true ↔
    index F B t i r q≠none ∧ Periods.Permit S t R i r q f := by
  have e := F.space.facts
  have v := a₁.fits.width
  have z := Periods.limits S
  have u : probe F B t i≤s.R := a₁.fits.early t i
  have y : g.d≤len B.early := by have := a₁.fits.large; omega
  have p := Periods.extra_iff (S:=S) (F:=F) (n:=radius s) a₁.hit y
    (by unfold radius;omega) (by unfold radius;omega)
  change (c.file.entry.isSome && decide (Periods.extra S (pocket F (radius s) t i)
    (probe F B t i) c.pitch))=true ↔ _
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,a₁.pitch,p,a₁.entry,Option.isSome_iff_ne_none]

theorem later : (reply F B t i r c).later=true ↔
    ¬blocked F t r ∧ B.step≤2*((r:Int)-((F.chart t).scalar i+B.reach)) := by
  have eq : (i:Int)+probe F B t i=(F.chart t).scalar i+B.reach := a₁.fits.position _ _
  have before : probe F B t i≤s.R := a₁.fits.early t i
  have e := a₁.hit.long
  have after := B.base.sp
  change (c.file.suffix.isSome &&
    decide (B.step≤2*((c.file.width:Int)-probe F B t i)))=true ↔ _
  rw [a₁.file,Bool.and_eq_true_iff,decide_eq_true_eq]
  change (Survey.allowed F (radius s) t r).isSome=true ∧
    B.step≤2*((min (B.step.toNat+s.R+len B.early) (r-i):Nat)- (probe F B t i:Int)) ↔ _
  apply and_congr
  · unfold Survey.allowed
    split <;> simp_all only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      not_true_eq_false,not_false_eq_true]
  omega

theorem live (yes : (reply F B t i r c).later=true) :
    c.file.suffix=some (pocket F (radius s) t r) := by
  rw [a₁.file]
  change Survey.allowed F (radius s) t r=_
  rw [Survey.allowed,ite_eq_right (a₁.later.mp yes).1]

theorem timed (eq : (q:Int)=ρ.q) :
    (reply F B t i r c).represent N ρ (r-((i:Int)+F.zeta t i)) := by
  constructor
  · change (c.pitch:Int)=_
    rw [a₁.pitch,eq]
  rw [scalar]
  rfl

theorem period : (reply F B t i r c).phase=High.shift f r := a₁.old

end Finding

end
end GSH.Startup
