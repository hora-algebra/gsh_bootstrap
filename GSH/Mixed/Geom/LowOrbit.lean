module

public import GSH.Mixed.Geom.LowTail

@[expose] public section

/-! Compare *any* earlier visit to the prospective post,
including one situated before the receiving origin. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

open Tape
variable {X : Timeline T R s C L D} {l r w : Tape α M D g.d}

namespace Receiving
variable (h : Receiving A X l r w k)
  (pa : A.Tiled P o) (pb : X.Tiled P o') (rel : o'=o+((headAt r:Int)-headAt l))
include h pa pb rel

theorem bounded (old : x≤headAt l+prospect s k w) (within : i≤n) :
    A.line.chart.step x i + headAt r ≤
      X.line.chart.step (headAt r+prospect s k w) n + headAt l := by
  have := A.line.chart.old_bound old within
  have := h.steps pa pb rel (Nat.le_refl _) n
  omega

theorem alive (old : x≤headAt l+prospect s k w) (within : i≤n)
    (live : X.line.chart.step (headAt r+prospect s k w) n < X.stop) :
    A.line.chart.step x i < A.stop := by
  have := h.stop
  have := h.bounded pa pb rel old within
  omega

theorem reached_end (old : x≤headAt l+prospect s k w)
    (past : A.stop≤A.line.chart.step x n) :
    X.stop≤X.line.chart.step (headAt r+prospect s k w) n := by
  have := h.stop
  have := h.bounded pa pb rel old (Nat.le_refl n)
  omega

theorem compulsory (late : prospect s k w < i) (live : headAt l+i<A.stop)
    (yes : A.line.post (headAt l+i)) :
    X.line.chart.compulsory (headAt r+i) ∧
      ∃ n, X.line.chart.step (headAt r+prospect s k w) n=headAt r+i := by
  have hit : X.line.post (headAt r+i) := h.later late yes
  have stop := (h.common pa pb rel).stop
  change A.stop-headAt l=X.stop-headAt r at stop
  have must := X.line.must (by rw [X.bounded]; omega) hit
  exact ⟨must,X.line.chart.reaches must (by omega)⟩

end Receiving
end
end GSH.Mixed.Geom
