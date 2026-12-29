module

public import GSH.Mixed.Geom.AlignedStrip

@[expose] public section

/-! Left-side natural breaks before the physical cut use only the
literal representative. On the right side the raw guard alone
prevents any disturbance needed to create a supplementary mark. -/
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
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b n n₂ c : Nat}

theorem Incoming.before_active (inc : Incoming K w a)
    (active : U.frame.kind≠.passive) (early : U.date≤a+2*g.d) :
    U.run.hi<a := by
  apply Nat.lt_of_not_ge
  intro after
  have live : K.kind (U.run.count R)≠.passive := active
  have onset := K.onset _ live
  have := Nat.mod_le (U.run.count R) g.period
  have := K.scales
  have := g.positive
  have before := inc.before U.ok.run after
  have long : U.run.pos R (2*g.base+10*g.d)≤U.run.stop R := Run.pos_mono (by omega)
  rw [U.run.pos_add] at long
  have := Nat.le_mul_of_pos_right (10*g.d) U.ok.run.positive
  have := U.leave
  have := U.frame.endTrim.isLt
  omega

theorem Panel.no_bridge_left (inc : Incoming K w a)
    (read : MatchesAt R w t n a c) (live : a≤w.length)
    (active : U.frame.kind≠.passive) (early : U.date≤a+2*g.d)
    (reach : n≤U.date) (place : U.stop+a=c+U.date) :
    ¬bridge T R.letter t U.stop := by
  have later := inc.before_active active early
  have : U.date≤U.run.hi := Nat.le_trans U.ok.early.2.2.2 U.ok.inner.1
  exact read.stops live active (by omega) later place

theorem Panel.Actual.no_bridge_right (act : U.Actual y)
    (guard : ∃ d m, Bare R w b d m ∧ m+2*g.d≤g.period ∧ n₂+g.d+m*g.d≤d)
    (active : U.frame.kind≠.passive) (past : b+2*g.d≤U.date)
    (reach : U.stop+4*g.d≤K.coord w n₂) :
    ¬bridge T R.letter t U.stop := by
  have := g.positive
  have := U.leave
  have := U.frame.endTrim.isLt
  have := U.ok.inner
  have := U.ok.run.small
  have := act.coords
  have bounded : U.date≤n₂ := by
    apply Nat.le_of_not_gt
    intro late
    have := K.coord_mono w (Nat.le_of_lt late)
    omega
  have := K.coord_mono w bounded
  obtain ⟨d,m,bare,short,room⟩ := guard
  have safe := bare.safe K U.ok.run (by omega) (by omega) (by omega)
  exact (act.literal active safe.local_clear).no_bridge active

theorem Panel.Actual.no_bridge_prefix (act : U.Actual y)
    (inc : Incoming K w a) (read : MatchesAt R w t n a c)
    (live : a≤w.length) (active : U.frame.kind≠.passive)
    (split : K.runs w=l++r) (safe : SameEnd R l n) (mem : U.run∈l)
    (prior : (K.next w .first l).out≤a) (fix : c+K.loss w .first l=a)
    (reach : c+n<U.stop+a) : ¬bridge T R.letter t U.stop := by
  have := act.date_le split mem
  have := act.early split safe mem (by omega)
  exact no_bridge_left inc read live active (by omega) (by omega) (by omega)

end
end GSH.Mixed.Geom
