module

public import GSH.Mixed.Geom.SameFuture
public import GSH.Mixed.Geom.LaterSites
public import GSH.Mixed.Core.StopGap

@[expose] public section

/-! A segment periodic in the literal observation costs at most
a fixed number of clock lengths, even if the stop is inside it. -/
set_option autoImplicit false
namespace GSH.Joining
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
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}
open GSH.Sites
variable {G G' : Run A} {l m r l' r' : List (Run A)}
  {v v' : Tape A M Y g.d} {p₁ p₂ : Prior} {U : Panel W w T t}

theorem frozen (Q : Recall.Line) (b : Nat) :
    Q.clock d b=Q.clock d (min b Q.bound) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : b+1≤Q.bound
    · rw [Nat.min_eq_left h]
    have searchAt : IsFirst Q.site Q.bound b (Q.pick b) := search _ _ _
    have := searchAt.lower
    rw [Recall.Line.clock_succ,ih,Nat.min_eq_right (show Q.bound≤b by omega),
      Nat.min_eq_right (show Q.bound≤b+1 by omega),Recall.Line.tick,ite_eq_right (by omega),Nat.add_zero]

theorem cheap (A₀ : Timeline T R s C L Y) (h : GSH.Sites.Low s A₀.observed a b) :
    A₀.cost b≤A₀.cost a+42*s.δ := by
  let l := a+s.δ+10*s.R
  have bound : min b A₀.line.bound≤A₀.line.pick l := by
    have pos : IsFirst A₀.line.site A₀.line.bound l (A₀.line.pick l) := search _ _ _
    have := pos.lower
    have := A₀.space.large
    apply Nat.le_of_not_gt
    intro early
    exact A₀.vacant h (x:=A₀.line.pick l) (by unfold l at *;omega) (by omega)
      (by rw [←A₀.bounded];omega) (pos.yes (by omega))
  have small := Nat.le_trans (A₀.line.ordered s.δ bound) (A₀.line.wait_cost s.δ l)
  have := A₀.space.large
  have := A₀.line.ending (δ:=s.δ) (b:=2*s.δ) a l (by unfold l;omega)
  unfold Timeline.cost
  rw [frozen A₀.line b]
  omega

def Reads (T : Action A M V) (R : Raw A g) (w : Word A) (a : Nat)
    (t : Tape A M Y g.d) (j : Nat) :=
  ∀ i, 0<i → i+4*g.d≤shelter g →
    observed T R t (j+i)=(High.line R.letter w (a+i:Nat),none)

theorem Reads.span (h : Reads T R w a t j)
    (yes : G.Yes R w L) (start : G.lo≤a+k) (last : a+n≤G.hi) (room : n+4*g.d≤shelter g)
    (align : s.g=g.d+1) :
    GSH.Sites.Low s (observed T R t) (j+k+1) (j+n) := by
  refine ⟨G.q,yes.positive,by have := yes.small;omega,?_⟩
  intro z l r
  let i := z-j
  have zi : z=j+i := by unfold i;omega
  rw [zi,Nat.add_assoc,h _ (by omega) (by omega),h _ (by omega) (by omega),
    yes.1.letters _ (by omega) (by omega),yes.1.letters _ (by omega) (by omega),
    ←Nat.add_assoc,Int.natCast_add,yes.1.primitive.2.1]
end
end GSH.Joining
