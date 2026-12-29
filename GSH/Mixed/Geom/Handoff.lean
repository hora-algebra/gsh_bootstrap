module

public import GSH.Mixed.Geom.Ramp

@[expose] public section

/-! A compulsory post earlier than the receiving V would have
to be the post of a later slot. This controls the force branch
of the default step, including exact arrival at a soft post. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}
open Tape
open GSH.Recall
variable {f f' : Frame α M D g.d} {u' v' : Tape α M D g.d} {r a b c n : Nat}

namespace Ramp
variable (h : Ramp A j u f v)
include h

theorem no_post (after : j<i) (early : i<post s u f v) :
    ¬A.line.post i := by
  intro forced
  have here := (A.post i).mp forced
  have := A.chart.void A.valid after ((A.site j).mp h.site) here
  obtain ⟨c,fc,e⟩ := here
  have pc : compulsory T R s A.text c := fc
  obtain ⟨x,k,d,y,r,read,active,_,center⟩ := pc.exact A.syntax_ok A.space
  have nonempty := (Kind.sides _).mpr (Or.inr active)
  have := d.isLt
  have := f.endTrim.isLt
  have := A.space.facts
  have := A.space.large
  have before : x<endAt u f := by
    rcases h.arrives.output.trichotomy read A.syntax_ok h.arrives.active nonempty with
      left|⟨same,_,eq,_,suffix⟩|right
    · omega
    · subst d r
      unfold post GSH.Sites.place atCenter locate at *
      omega
    · unfold post GSH.Sites.place atCenter locate at *
      omega
  have := h.earlier x (read.active nonempty) before
  unfold GSH.Sites.place locate at *
  omega

theorem force : min (post s u f v) A.stop≤A.line.force j := by
  have first : IsFirst A.line.post A.stop (j+1) (A.line.force j) := search _ _ _
  have := first.lower
  apply Nat.le_of_not_gt
  intro bad
  exact h.no_post (i:=A.line.force j) (by omega) (by omega) (first.yes (by omega))

theorem reached : min (post s u f v) A.stop≤A.line.next j := by
  rw [Line.next,ite_eq_left (show j<A.line.bound from h.live)]
  exact Nat.le_min.mpr ⟨h.ordinary,h.force⟩

theorem crossed (earlier : i≤post s u f v) :
    min i A.stop≤A.line.next j ∧ A.cost (min i A.stop)≤A.cost j+100*s.δ := by
  have := h.reached
  exact ⟨by omega,A.cost_short h.live (by omega)⟩

theorem soft (right : f.kind.right) (soft : f.kind.hard=false) :
    A.line.next j=min (post s u f v) A.stop := by
  apply Nat.le_antisymm _ h.reached
  have upper : A.line.next j≤A.stop := A.line.next_bounded h.live
  by_cases live : post s u f v<A.stop
  · have endAt : A.line.next j≤post s u f v :=
      A.line.must live (h.arrives.post_forced right soft) j h.boundary.2.2
    omega
  omega

theorem halted (hard : A.stop=halt s u f) : A.line.next j=A.stop := by
  have upper : A.line.next j≤A.stop := A.line.next_bounded h.live
  have := h.reached
  have := h.arrives.geometry
  omega

theorem orbit (later : 0<n) :
    min (post s u f v) A.stop≤A.line.chart.step j n :=
  Nat.le_trans h.reached (A.line.chart.order_time (show 1≤n from later) j)

end Ramp
end
end GSH.Mixed.Geom
