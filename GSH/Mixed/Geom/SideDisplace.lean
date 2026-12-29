module

public import GSH.Mixed.Geom.Classify

@[expose] public section

/-! On a complete arm the displacement relative to the
projected seam has its actual sign. Beyond the exterior guard
one still has a one-sided bound by monotonicity. -/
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
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

theorem HighJoin.west_member (link : HighJoin K w l r B q a b)
    (yes : F.Yes R w (2*K.pre)) (early : F.hi<a) : F∈l := by
  have order := K.runs_sorted w
  have mem := (K.mem_runs w).mpr yes
  rw [link.order,List.append_assoc] at order mem
  change F∈l++B.run::(q.map Group.run++r) at mem
  rcases List.mem_append.mp mem with early|later
  · exact early
  have := link.first
  have := link.list.good.bounds
  rcases List.mem_cons.mp later with self|last
  · subst F;omega
  have before : B.run.Before F :=
    (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ last
  have := link.list.good.bulky link.list.positive
  have := K.wide
  have := link.list.good.1.ordered yes (by omega) before
  have := yes.extent (by have := g.positive;omega)
  omega

namespace HighMeeting
variable (h : HighMeeting K w n a b n₂) (act : U.Actual y)
include h act

theorem west_date (early : U.run.hi<a) :
    U.stop+a≤K.coord w b+max n U.date ∧
    (n≤U.date → U.stop+a=K.coord w b+U.date) := by
  have := h.placed
  have := h.long
  have := h.live
  have := act.coords
  have := U.leave
  have := U.ok.inner
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with eq|⟨l,r,B,q,link⟩
  · subst b
    have e := h.direct_straight.fix a (by omega) (by omega)
    by_cases past : n≤U.date
    · have := h.direct_straight.fix U.date past (by omega)
      omega
    have := K.coord_mono w (show U.date≤n by omega)
    omega
  obtain ⟨d,m,bare,short,inner⟩ := h.coverL
  have safe := link.protect_left bare short inner h.placed
  obtain ⟨d',m',bare',short',inner'⟩ := h.coverR
  have meet := link.seam (link.protect bare' short' (by omega) (Nat.le_refl _))
  unfold Join.contact at meet
  have pos := link.order
  rw [List.append_assoc] at pos
  by_cases past : n≤U.date
  · have more := act.date_le pos (link.west_member U.ok.run early)
    have := Control.coord_early safe pos past more
    omega
  have := K.coord_mono w (show U.date≤n by omega)
  have := Control.coord_prefix safe pos
  omega

theorem east_start (late : b<U.run.lo) :
    K.coord w b+min n₂ U.first≤U.start+b ∧
    (U.first≤n₂ → U.start+b=K.coord w b+U.first) := by
  have := h.long
  have := U.enter
  have := U.ok.run.offset
  have := act.coords
  by_cases within : U.first≤n₂
  · have := h.straight.fix U.first (by omega) within
    omega
  have := h.straight.fix n₂ (by omega) (by omega)
  have := K.coord_mono w (show n₂≤U.first by omega)
  omega

end HighMeeting
end
end GSH.Mixed.Geom
