module

public import GSH.Mixed.Geom.Pending

@[expose] public section

/-!
The physical prospective post. No site is added to a hypothetical
earlier history. Every inherited compulsory post is at or before
the prospective post; the common orbit downstream uses the true
posts from the receiving suffix.
-/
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

structure Receiving (A X : Timeline T R s C L D) (l r w : Tape α M D g.d) (k : Nat) :
    Prop where
  fromA : A.text=l++w
  fromB : X.text=r++w
  capA : pending l ≤ k
  capB : pending r ≤ k
  left : headAt l ≤ A.stop
  right : headAt r ≤ X.stop
  stop : A.stop+headAt r=X.stop+headAt l

namespace Receiving
variable (h : Receiving A X l r w k)
include h

theorem symm : Receiving X A r l w k :=
  ⟨h.fromB,h.fromA,h.capB,h.capA,h.right,h.left,h.stop.symm⟩

theorem shield : Shield A X (headAt l) (headAt r) :=
  shared_suffix (k:=0) ⟨l,r,w,h.fromA,h.fromB,rfl,rfl⟩ (Nat.zero_le _) h.left h.right h.stop

theorem later (strict : prospect s k w < i)
    (yes : (A.line.suffix (headAt l)).post i) :
    (X.line.suffix (headAt r)).post i := by
  change A.line.post (headAt l+i) at yes
  change X.line.post (headAt r+i)
  rw [A.post] at yes
  rw [X.post]
  obtain ⟨c,use,e⟩ := yes
  obtain ⟨x,q,j,y,v,out,right,soft,rfl⟩ :=
    Tape.compulsory.exact use A.syntax_ok A.space
  have active := (Kind.sides q).mpr (Or.inr right)
  rw [h.fromA] at out
  rcases out.split with ⟨u,old,rfl⟩|future
  · have := inherited old active h.capA w s
    omega
  · have transfer := future.prepend r
    have here := future.bounds
    have newAt : width r+(x-width l)=((headAt r+(x-headAt l):Nat):Int) := by
      unfold headAt width at *; omega
    rw [←h.fromB,newAt] at transfer
    have now := (transfer.forced_iff active X.syntax_ok X.space T R).mpr ⟨right,soft⟩
    exact ⟨_,now,by
      unfold GSH.Sites.place locate at *
      unfold headAt width at *
      omega⟩

theorem posts (strict : prospect s k w < i) :
    (A.line.suffix (headAt l)).post i=(X.line.suffix (headAt r)).post i :=
  Bool.eq_iff_iff.mpr ⟨h.later strict,h.symm.later strict⟩

variable (pa : A.Tiled P o) (pb : X.Tiled P o')
  (rel : o'=o+((headAt r:Int)-headAt l))
include pa pb rel

theorem common :
    (A.line.suffix (headAt l)).Common (X.line.suffix (headAt r)) (prospect s k w) := by
  refine ⟨h.shield.bounds,?_,fun _ lo _ => h.posts lo,?_,rfl⟩
  · intro i lo _
    have := A.threshold (headAt l+prospect s k w)
    rw [Line.theta_suffix] at this
    exact h.shield.site (by omega)
  · intro i lo
    apply h.shield.toParallel.theta pa pb rel
    unfold prospect at lo
    omega

theorem steps (after : prospect s k w ≤ i) (n : Nat) :
    A.line.chart.step (headAt l+i) n + headAt r =
      X.line.chart.step (headAt r+i) n + headAt l := by
  rw [Line.step_suffix (P:=A.line) h.left,Line.step_suffix (P:=X.line) h.right,
    (h.common pa pb rel).orbit after]
  omega

theorem previous (old : i≤prospect s k w) (n : Nat) :
    A.line.chart.step (headAt l+i) n + headAt r ≤
      X.line.chart.step (headAt r+prospect s k w) n + headAt l := by
  rw [Line.step_suffix (P:=A.line) h.left,Line.step_suffix (P:=X.line) h.right]
  have := (h.common pa pb rel).old_bound old n
  omega

end Receiving
end
end GSH.Mixed.Geom
