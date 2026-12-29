module

public import GSH.Mixed.Geom.ParallelStop

@[expose] public section

/-! The two geometric prefixes permitted at a low receipt. The
physical displacement supplies a single common upper bound for
their inherited timers. All positive signals, every actual
subsequent post and the default orbit agree. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}


theorem early_free (h : WellFormed L w) (v : Geom.Tape α M D g.d)
    (lo : 0<i) (hi : i<L) : ¬Active (v++w) (headAt v+i) := by
  rintro ⟨_,_,_,_,e,active⟩
  rcases e.split with ⟨_,a,_⟩|a
  · have := a.bounds
    unfold headAt width at *
    omega
  have := a.active_after h active
  unfold headAt width at *
  omega

theorem observed_append (wf : WellFormed L w)
    (l r : Geom.Tape α M D g.d) (space : Wide s g.d L) (lo : 0<i) :
    observed T R (l++w) (headAt l+i)=observed T R (r++w) (headAt r+i) := by
  have eq : Together (l++w) (r++w) (headAt l) (headAt r) 0 :=
    ⟨l,r,w,rfl,rfl,rfl,rfl⟩
  by_cases late : 3*g.d<i
  · exact eq.signal T R.letter (by omega)
  have small : i<L := by have := space.facts;omega
  unfold observed
  rw [signal_ext (early_free wf l lo small),signal_ext (early_free wf r lo small)]
  exact eq.base T R.letter lo

structure LowParallel (F : Almanac T R s C L D)
    (l r w : Geom.Tape α M D g.d) (k : Nat) : Prop where
  final : F.Final
  last : Boundary.AtLast F
  left : History L l
  right : History L r
  tail : WellFormed L w
  capL : pending l≤k
  capR : pending r≤k

namespace LowParallel
variable (h : LowParallel F l r w k)
include h

theorem symm : LowParallel F r l w k :=
  ⟨h.final,h.last,h.right,h.left,h.tail,h.capR,h.capL⟩

theorem old : WellFormed L (l++w) := h.left.1.append h.tail
theorem new : WellFormed L (r++w) := h.right.1.append h.tail

theorem rel : F.o (r++w)=F.o (l++w)+((headAt r:Int)-headAt l) := by
  rw [h.last,h.last,head_advance,head_advance];omega

theorem receiving :
    Receiving (F.actual (l++w) h.old) (F.actual (r++w) h.new) l r w k := by
  refine ⟨rfl,rfl,h.capL,h.capR,h.final.head h.left.2 h.tail,h.final.head h.right.2 h.tail,?_⟩
  change F.stop (l++w)+headAt r=F.stop (r++w)+headAt l
  rw [h.final.prepend h.left.2 h.tail,h.final.prepend h.right.2 h.tail];omega

theorem boundary : Boundary.Suffix F (l++w) (r++w) (headAt l) (headAt r) :=
  ⟨h.old,h.new,h.rel,fun _ => observed_append h.tail l r F.space,h.receiving.shield⟩

theorem common :
    ((F.line (l++w)).suffix (headAt l)).Common
      ((F.line (r++w)).suffix (headAt r)) (prospect s k w) :=
  h.receiving.common (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w)) rfl rfl h.rel

theorem later (after : prospect s k w<i) :
    (F.line (l++w)).post (headAt l+i)=(F.line (r++w)).post (headAt r+i) :=
  h.receiving.posts after

theorem steps (after : prospect s k w≤i) (n : Nat) :
    (F.line (l++w)).chart.step (headAt l+i) n+headAt r=
      (F.line (r++w)).chart.step (headAt r+i) n+headAt l :=
  h.receiving.steps (P:=F.P) (o:=F.o (l++w)) (o':=F.o (r++w)) rfl rfl h.rel after n

theorem prior (old : i≤headAt l+prospect s k w) (n : Nat) :
    (F.line (l++w)).chart.step i n+headAt r≤
      (F.line (r++w)).chart.step (headAt r+prospect s k w) n+headAt l := by
  have e := h.steps (Nat.le_refl _) n
  have m := (F.line (l++w)).chart.order_start old n
  omega

end LowParallel
end
end GSH.Mixed.Cold
