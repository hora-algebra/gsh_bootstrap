module

public import GSH.Mixed.Geom.GuardBridge

@[expose] public section

/-! A nonempty group at a high-high meeting can only be the last.
Its active status forces a long receiving portion on its own phase.
Every later active output is also safely inside the right side. -/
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
  {U : Panel K w T t} {a b n n₂ c : Nat}
  {B Q : Group α} {q : List (Group α)}

theorem Group.Sequence.nonempty_end (h : Group.Sequence K w B q)
    (left : B.x<2*g.base) (right : (Group.terminal B q).y<1502*g.base)
    (mem : F∈Group.runs B q) (active : K.kind (F.count R)≠.passive) :
    Group.endAt R B q+5*g.d≤F.stop R := by
  have := K.scales
  have := g.positive
  induction h generalizing F with
  | @final B good pos =>
    have e : F=B.run := by simpa [Group.runs] using mem
    subst F
    change B.y<1502*g.base at right
    have large : 90*g.base≤B.x+B.y := Nat.le_of_not_gt (fun tiny => active (good.passive tiny))
    have := Nat.le_mul_of_pos_right B.y good.1.positive
    rw [Group.endAt,good.right_length]
    omega
  | @cons B Q l m pos rest ih =>
    change F∈B.run::Group.runs Q l at mem
    have := m.ages
    rcases List.mem_cons.mp mem with rfl|mem
    · exact (active (m.left.passive (by omega))).elim
    exact ih (by omega) right mem active

theorem HighJoin.late_active (h : HighJoin K w l r B q a b)
    (mem : U.run∈Group.runs B q++r) (active : U.frame.kind≠.passive) :
    b+2*g.d≤U.date := by
  have := U.leave
  have := U.frame.endTrim.isLt
  rcases List.mem_append.mp mem with middle|later
  · have e := h.list.nonempty_end (h.left.age h.list.good h.first)
      (h.right.age h.list.end_good.1 ((Group.terminal_last R B q).trans h.last)
        h.list.end_good.2) middle active
    have := h.last
    omega
  have := h.beyond later
  have := U.ok.run.span
  have := K.wide
  omega

theorem HighJoin.no_bridge (h : HighJoin K w l r B q a b)
    (act : U.Actual y) (active : U.frame.kind≠.passive)
    (read : MatchesAt R w t n a c)
    (eq : c+K.loss w .first l=a)
    (safe : SameEnd R l n)
    (guard : ∃ d m, Bare R w b d m ∧ m+2*g.d≤g.period ∧ n₂+g.d+m*g.d≤d)
    (before : c+n<U.stop+a) (after : U.stop+4*g.d≤K.coord w n₂) :
    ¬Tape.bridge T R.letter t U.stop := by
  have split := h.order
  rw [List.append_assoc] at split
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [split] at mem
  rcases List.mem_append.mp mem with prior|later
  · have := h.list.good.bounds
    have := h.first
    have := h.enter
    exact act.no_bridge_prefix h.left read (by omega) active split safe prior
      (by omega) eq before
  exact act.no_bridge_right guard active (h.late_active later active) after

end
end GSH.Mixed.Geom
