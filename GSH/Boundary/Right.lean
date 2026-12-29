module

public import GSH.Mixed.Geom.FinalPanel
public import GSH.Mixed.Geom.TwinShield
public import GSH.Mixed.Geom.Angular
public import GSH.Service.Tile
public import GSH.Mixed.Live

@[expose] public section

/-! The translated grid near the joining point needs the strict
positive part of the common suffix. The seam gap itself can contain
a different mark on the two traces. -/
set_option autoImplicit false
namespace GSH.Boundary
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

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Mix.Tiles
variable {F' : Almanac T R s C L Y}
    {A₁ : Timeline T R s C L Y}
    {ha : WellFormed L t} {hb : WellFormed L u}
    {α β : Int} {p₁ p₂ c c' : Nat}


def AtLast (F : Almanac T R s C L Y) := ∀ t, F.o t=headAt t

structure Suffix (F : Almanac T R s C L Y) (t u : Tape A M Y g.d) (a b : Nat) : Prop where
  ha : WellFormed L t
  hb : WellFormed L u
  rel : F.o u=F.o t+((b:Int)-a)
  seen : ∀ n, 0<n → observed T R t (a+n)=observed T R u (b+n)
  shield : Shield (F.actual t ha) (F.actual u hb) a b

theorem from_twin (last : AtLast F) (fin : F.Final)
    (a₀ : WellFormed L t) (b₀ : WellFormed L u)
    (size : L≤80*g.base) (live : W.coord w a≤F.stop t)
    (h : TwinSuffix T W w w' a b o o' t u) :
    Suffix F t u (W.coord w a) (W.coord w' b) := by
  refine ⟨a₀,b₀,?_,fun _ => h.observed,?_⟩
  · have := h.lengths
    rw [last,last];omega
  have e : F.stop t+W.coord w' b=F.stop u+W.coord w a := by
    rw [fin,fin]
    exact h.stop_final size F.space
  exact TwinSuffix.shield (A:=F.actual t a₀) (A':=F.actual u b₀) h size live e

namespace Suffix
variable (h : Suffix F t u a b)
include h

theorem symm : Suffix F u t b a :=
  ⟨h.hb,h.ha,by have := h.rel;omega,fun n v => (h.seen n v).symm,h.shield.symm⟩

theorem signal (pos : 0<n) : (F.chart t).signal (a+n) ↔ (F.chart u).signal (b+n) := by
  let U := F.actual t h.ha
  let V₀ := F.actual u h.hb
  have eq : headAt t+b=headAt u+a := h.shield.full
  unfold headAt at eq
  change U.chart.signal _ ↔ V₀.chart.signal _
  rw [U.signal_at,V₀.signal_at]
  have same : GSH.Sites.Across U.observed (a+n) V₀.observed (b+n) (61*s.g) :=
    fun j _ => by rw [Nat.add_assoc,Nat.add_assoc];exact h.seen _ (by omega)
  exact and_congr (by dsimp only [U,V₀,Almanac.actual,Timeline.make];omega)
    (GSH.Sites.Minima.forward C same)

theorem grid (near : (a:Int)≤x+F.P.program.delay) :
    F.grid u (x+((b:Int)-a))=(F.grid t x).move ((b:Int)-a) := by
  let U := F.actual t h.ha
  let V₀ := F.actual u h.hb
  change F.P.grid (F.o u) V₀.marks _=(F.P.grid (F.o t) U.marks x).move _
  rw [h.rel]
  apply Translate.later _ _ _ _ U.sorted V₀.sorted
  intro z high
  let n := (z-a).toNat
  have l : z=((a+n:Nat):Int) := by unfold n;omega
  have r : z+((b:Int)-a)=((b+n:Nat):Int) := by unfold n;omega
  rw [r,l,U.marked,V₀.marked]
  exact h.signal (by unfold n;omega)

theorem right (late : s.δ+200*s.R≤n) :
    ((F.line t).suffix a).Right ((F.line u).suffix b) n :=
  h.shield.right_list (P:=F.P) (o:=F.o t) (o':=F.o u) rfl rfl h.rel late

end Suffix
end
end GSH.Boundary
