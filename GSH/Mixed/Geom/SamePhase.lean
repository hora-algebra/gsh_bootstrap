module

public import GSH.Mixed.Geom.HeadTrace

@[expose] public section

/-! Apparent same-phase continuation (12.6). All pads then
belong to the left support, and there are no pads at all for
a large permitted phase. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c : Nat} {B Q : Group α} {q : List (Group α)}
  {P : Pins K}

namespace HighJoin

theorem same (z : HighJoin K w l r B q a b)
    (text : t=K.project w T y) (shifted : Shifted P w a F)
    (west : P.lamp.clean (line R.letter w) a)
    (right : RightTest P w b) (safe : Unchanged R r b)
    (clean : Across T R t (K.coord w b) F.q (atGap F a (K.coord w b))) :
    B.run=F := by
  apply Classical.byContradiction
  intro unlike
  obtain ⟨U,act,e,trace⟩ := z.head text (.shifted shifted) right safe
  obtain ⟨tiny,before⟩ := shifted.unlike z.list.good z.first unlike
  have := shifted.live
  have := shifted.support.offset
  have := shifted.past
  have := z.list.good.bounds
  have := z.first
  have := g.positive
  have := K.wide
  by_cases small : F.q≤K.Q₀
  · have same := trace.small_phase e clean z.list.positive (Nat.le_of_lt tiny) small
    rw [z.first] at same
    have equal := atGap.unique _ _ _ same
    exact unlike (z.list.good.1.touch (a:=a) shifted.support (by omega)
      (by omega) equal (by omega) (by omega) (by omega) (by omega))
  by_cases other : B.run.q≤K.Q₀
  · exact trace.no_tiny e act clean z.list.positive (Nat.le_of_lt tiny)
      other (by omega) shifted.support before (by omega)
  exact trace.no_zero_left e clean z.list.positive
    (P.no_left z.list.good z.first (by omega) west) (by omega)

theorem single (z : HighJoin K w l r B q a b)
    (text : t=K.project w T y) (shifted : Shifted P w a F)
    (west : P.lamp.clean (line R.letter w) a)
    (right : RightTest P w b) (safe : Unchanged R r b)
    (clean : Across T R t (K.coord w b) F.q (atGap F a (K.coord w b))) :
    B.run=F ∧ F.q≤K.Q₀ ∧ q=[] := by
  have same := z.same text shifted west right safe clean
  subst F
  have small : B.run.q≤K.Q₀ :=
    Nat.le_of_not_gt (fun large => Pins.not_aligned shifted.support shifted.legal
      large (z.first ▸ z.list.good.first_aligned))
  refine ⟨rfl,small,?_⟩
  cases q with
  | nil => rfl
  | cons Q q =>
    obtain ⟨U,_,e,trace⟩ := z.second text right safe
    cases z.list with
    | cons m _ h =>
      have := m.tiny
      have agree := trace.small_phase e clean h.positive (by omega) small
      have phase := Group.phase_step m.left (K.coord w b)
      rw [z.first,m.junction] at phase
      have eq := atGap.unique _ _ _ (agree.trans phase)
      have := m.left.bounds
      have := m.right.bounds
      have := m.junction
      have := g.positive
      have := K.wide
      have impossible := m.right.1.touch (a:=Q.first R) m.left.1 (by omega)
        (by omega) eq (by omega) (by omega) (by omega) (by omega)
      exact (Run.Before.irrefl B.run (impossible ▸ m.earlier)).elim

end HighJoin
end
end GSH.Mixed.Geom
