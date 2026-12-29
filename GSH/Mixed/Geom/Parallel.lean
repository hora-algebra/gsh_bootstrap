module

public import GSH.Mixed.Geom.TapeLater
public import GSH.Mixed.Geom.GridShift

@[expose] public section

/-!
On corresponding right suffixes the strict marker set, grid and
scalar positions are translated by the exact difference of prefix
lengths. For ordinary histories with the same tape suffix this is
automatic. More generally a receiving suffix may leave a bounded
initial collar unobserved.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n : Nat} {P : Tiling s} {o o' : Int}

structure Parallel (A : Timeline T R s C L D) (B : Timeline T R s C L D') (a b : Nat) : Prop where
  left : a ≤ A.stop
  right : b ≤ B.stop
  stop : A.stop+b=B.stop+a
  full : Tape.headAt A.text+b = Tape.headAt B.text+a
  same : ∀ i, s.R ≤ i → A.observed (a+i) = B.observed (b+i)

namespace Parallel
variable (h : Parallel A B a b)
include h

theorem symm : Parallel B A b a :=
  ⟨h.right,h.left,h.stop.symm,h.full.symm,fun i t => (h.same i t).symm⟩

theorem markers (late : s.R ≤ i) : A.chart.signal (a+i) ↔ B.chart.signal (b+i) := by
  have eq := h.full
  unfold Tape.headAt at eq
  rw [A.signal_at,B.signal_at]
  have cross : GSH.Sites.Across A.observed (a+i) B.observed (b+i) (61*s.g) :=
    fun j _ => by rw [Nat.add_assoc,Nat.add_assoc]; exact h.same _ (by omega)
  exact and_congr (by omega) (GSH.Sites.Minima.forward C cross)

theorem marker_later {x : Int} (late : (a:Int)+s.R ≤ x) :
    x ∈ A.marks ↔ x+((b:Int)-a) ∈ B.marks := by
  let i := (x-a).toNat
  have eq : x=((a+i:Nat):Int) := by unfold i; omega
  have eq' : x+((b:Int)-a)=((b+i:Nat):Int) := by unfold i; omega
  rw [eq',eq,A.marked,B.marked]
  exact h.markers (by unfold i;omega)

theorem grid (_pa : A.Tiled P o) (_pb : B.Tiled P o')
    (relative : o'=o+((b:Int)-a)) {x : Int} (late : (a:Int)+s.R ≤ x+P.program.delay) :
    P.grid o' B.marks (x+((b:Int)-a)) = (P.grid o A.marks x).move ((b:Int)-a) := by
  subst o'
  exact Translate.later P.program o _ _ A.sorted B.sorted
    (fun _ l => h.marker_later (by omega))

theorem scalar (pa : A.Tiled P o) (pb : B.Tiled P o')
    (relative : o'=o+((b:Int)-a)) (late : s.R ≤ i) :
    A.chart.scalar (a+i)+b=B.chart.scalar (b+i)+a := by
  have := P.nonnegative
  have e := h.grid pa pb relative (x:=(a+i:Nat)) (by omega)
  have z := GSH.Mix.Tiles.anchor_move P.D (P.N*P.D) e
  rw [show ((a+i:Nat):Int)+((b:Int)-a)=((b+i:Nat):Int) by omega,←pb.anchor,←pa.anchor] at z
  omega

theorem theta (pa : A.Tiled P o) (pb : B.Tiled P o')
    (relative : o'=o+((b:Int)-a)) (late : s.R ≤ i) :
    (A.line.suffix a).theta i = (B.line.suffix b).theta i := by
  have := h.scalar pa pb relative late
  change A.chart.scalar (a+i)+s.δ+300*s.R-a = B.chart.scalar (b+i)+s.δ+300*s.R-b
  omega

theorem back (late : 101*s.R ≤ i) :
    Back A.observed (a+i) B.observed (b+i) (100*s.R) := by
  intro j le
  rw [show a+i-j=a+(i-j) by omega,show b+i-j=b+(i-j) by omega]
  exact h.same _ (by omega)

theorem broken (late : 101*s.R ≤ i)
    (hit : Tape.broken T R s A.text (a+i)) : Tape.broken T R s B.text (b+i) := by
  have := hit.1
  have full := h.full
  unfold Tape.headAt at full
  exact ⟨by omega,(h.back late).here hit.2 (by omega)⟩

theorem ordinary (late : 101*s.R ≤ i) (hit : Tape.broken T R s A.text (a+i)) :
    ordinaryOffset R A.observed (a+i) (100*s.R) =
      ordinaryOffset R B.observed (b+i) (100*s.R) :=
  (h.back late).ordinary hit.2 (by omega) A.space.align

end Parallel
end
end GSH.Mixed.Geom
