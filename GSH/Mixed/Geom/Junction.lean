module

public import GSH.Mixed.Geom.Group

@[expose] public section

/-!
A physical junction forces the true long preview. Distinct
neighboring pad groups have no intervening support. If the
sending group has no right incidence, its output never passes
the physical junction, so the induction on entering ports is
independent of the number of subsequent pad groups.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Group
variable {B Q : Group α}

structure Meets (K : Control R) (w : Word α) (B Q : Group α) : Prop where
  left : B.Good K w
  right : Q.Good K w
  earlier : B.run.Before Q.run
  junction : B.last R=Q.first R

namespace Meets
variable (h : Meets K w B Q)
include h

theorem tiny : B.y*B.run.q+Q.x*Q.run.q<2*g.d := by
  have := K.wide
  have := g.positive
  have := h.left.1.ordered_aligned h.right.1 (by omega) (by omega) h.earlier
  have := h.left.right_length
  have := Good.left_length Q R
  have := h.junction
  omega

theorem immediate (a : F.Yes R w (2*K.pre)) (l : B.run.Before F) (r : F.Before Q.run) :
    False := by
  have := K.wide
  have := g.positive
  have := h.left.1.ordered a (by omega) l
  have := a.ordered h.right.1 (by omega) r
  have := h.left.bounds
  have := h.right.bounds
  have := h.junction
  have := a.extent (by omega)
  omega

theorem anchor (long : Q.Many K) : B.run.anchor w K=B.x+B.z*g.period := by
  have := K.wide
  have := h.left.2
  apply h.left.1.junction h.right.1 K (by omega) (by omega) h.earlier long (by omega)
  change Q.run.Aligned R (B.last R)
  rw [h.junction]
  exact h.right.first_aligned

theorem cap (long : Q.Many K) (short : B.x+B.y<g.period) (inward : p.out≤B.first R) :
    (B.run.plan K w p).cap K=B.x+B.z*g.period := by
  have endAt := (h.left.before short inward).2
  have le := h.left.1.pos_le.mp endAt
  change (B.run.plan K w p).e K≤B.x+B.z*g.period at le
  unfold Plan.cap
  have e : (B.run.plan K w p).b=B.x+B.z*g.period := h.anchor long
  rw [e,ite_eq_right (by omega)]

theorem output (long : Q.Many K) (short : B.x+B.y<g.period) (inward : p.out≤B.first R)
    (clear : B.Free K) (ready : B.run.Ready K w p) :
    B.run.output K w p≤B.last R := by
  have cap := ready.good.v_cap clear
  rw [h.cap long short inward] at cap
  exact Run.pos_mono cap

theorem next (long : Q.Many K) (short : B.x+B.y<g.period) (inward : p.out≤B.first R)
    (clear : B.Free K) (ready : B.run.Ready K w p) :
    (B.run.after K w p).out≤Q.first R :=
  Nat.le_trans (h.output long short inward clear ready) (Nat.le_of_eq h.junction)

theorem left_only (ready : B.run.Ready K w p) (active : K.kind (B.run.count R) ≠ .passive)
    (clear : B.Free K) : B.run.output K w p≤Q.run.start R ∧
      Q.run.entry R (B.run.after K w p)=0 := by
  have e := ready.left_output active clear
  exact ⟨e.symm ▸ ready.short_le h.right.1 h.earlier,ready.next_first h.right.1 h.earlier e⟩

end Meets
end Group
end
end GSH.Mixed.Geom
