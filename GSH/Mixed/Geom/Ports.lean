module

public import GSH.Mixed.Geom.Plan

@[expose] public section

/-! Port selection and disjoint raw intervals. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High
open scoped Classical
noncomputable section

namespace Run
variable {α : Type} {g : RawScale} {R : Raw α g} (A : Run α) (K : Control R)
  (w : Word α) (p : Prior)

def plan : Plan :=
  ⟨A.count R,A.q,A.entry R p,A.short R w,A.anchor w K,p.near (A.start R) g.d⟩

def output := A.pos R ((A.plan K w p).v K)
def eraseEnd := A.pos R ((A.plan K w p).e K)
def after : Prior := ⟨A.output K w p,some (A.stop R)⟩

structure Ready : Prop where
  run : A.Yes R w (2*K.pre)
  starts : p.Ready (A.start R) g.d

variable {A K w p} {B : Run α}

namespace Ready

theorem good (a : A.Ready K w p) : (A.plan K w p).Good K := by
  have := K.wide
  exact ⟨a.run.positive,a.run.small,a.run.2,a.run.entry_trim a.starts,
    (a.run.short_end (by omega)).2,(a.run.anchor_bounds K (by omega)).1,
    (a.run.anchor_bounds K (by omega)).2⟩

theorem early (a : A.Ready K w p) :
    p.out ≤ A.input R p ∧ A.input R p ≤ A.eraseEnd K w p ∧
    A.eraseEnd K w p ≤ A.output K w p ∧ A.output K w p ≤ A.stop R :=
  ⟨a.run.out_le_input,pos_mono a.good.del_ends.1,pos_mono a.good.v_bounds.2.1,
    pos_mono a.good.v_bounds.2.2⟩

theorem inner (a : A.Ready K w p) :
    A.stop R ≤ A.hi ∧ A.hi < A.stop R + A.q := by
  have := K.wide
  have := g.positive
  exact a.run.inner (by omega)

theorem within (a : A.Ready K w p) : A.output K w p ≤ w.length :=
  Nat.le_trans a.early.2.2.2 (Nat.le_trans a.inner.1 a.run.support.right)

theorem input_aligned (a : A.Ready K w p) : A.Aligned R (A.input R p) :=
  a.run.entry_aligned (by have := K.wide; omega) a.starts

theorem erase_aligned (a : A.Ready K w p) : A.Aligned R (A.eraseEnd K w p) :=
  ⟨_,Nat.le_trans a.good.v_bounds.2.1 a.good.v_bounds.2.2,rfl⟩

theorem output_aligned (a : A.Ready K w p) : A.Aligned R (A.output K w p) :=
  ⟨_,a.good.v_bounds.2.2,rfl⟩

theorem port_trims (a : A.Ready K w p) :
    A.start R ≤ A.input R p ∧ A.input R p ≤ A.start R+3*g.d ∧
    A.output K w p ≤ A.stop R ∧ A.stop R ≤ A.output K w p+3*g.d := by
  have z := a.run.entry_bound a.starts
  have e := A.pos_diff R (i:=(A.plan K w p).v K) (j:=A.count R) a.good.v_bounds.2.2
  change A.stop R = A.output K w p+_ at e
  have t := a.good.v_trim
  change (A.count R - (A.plan K w p).v K) * A.q ≤ 3*g.d at t
  exact ⟨z.1,z.2,a.early.2.2.2,by omega⟩

theorem erase_length (_a : A.Ready K w p) :
    A.eraseEnd K w p = A.input R p + (A.plan K w p).del K * A.q :=
  A.pos_add R _ _

theorem output_length (a : A.Ready K w p) :
    A.output K w p = A.eraseEnd K w p + (A.plan K w p).copies K * A.q := by
  unfold output
  rw [←a.good.split]
  exact A.pos_add R _ _

theorem after_ready (a : A.Ready K w p) (b : B.Yes R w (2*K.pre)) (o : A.Before B) :
    B.Ready K w (A.after K w p) := by
  have := g.positive
  have := K.wide
  exact ⟨b,Nat.le_trans a.early.2.2.2
    (Nat.le_of_lt (a.run.ordered_aligned b (by omega) (by omega) o))⟩

theorem after_le (a : A.Ready K w p) (b : B.Yes R w (2*K.pre)) (o : A.Before B) :
    A.output K w p ≤ B.input R (A.after K w p) :=
  (a.after_ready b o).early.1

theorem short_le (a : A.Ready K w p) (b : B.Yes R w (2*K.pre)) (o : A.Before B) :
    A.pos R (A.short R w) ≤ B.start R := by
  have := K.wide
  exact a.run.short_next b (by omega) (by omega) o

theorem left_output (a : A.Ready K w p) (active : K.kind (A.count R) ≠ .passive)
    (left : (K.kind (A.count R)).right = false) : A.output K w p = A.pos R (A.short R w) := by
  unfold output
  rw [a.good.v_default left,a.good.active_chosen active]
  rfl

theorem next_first (a : A.Ready K w p) (b : B.Yes R w (2*K.pre)) (o : A.Before B)
    (e : A.output K w p = A.pos R (A.short R w)) :
    B.entry R (A.after K w p) = 0 := by
  apply b.first_input
  change A.output K w p ≤ _
  rw [e]
  exact a.short_le b o

end Ready
end Run
end
end GSH.Mixed.Geom
