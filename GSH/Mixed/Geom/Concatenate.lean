module

public import GSH.Mixed.Geom.PadRange

@[expose] public section

/-! Equal aligned supports combine into a single group. Two
distinct maximal supports of adjacent pads are chronologically
successive and both see the true physical junction. -/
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

def combine (B Q : Group α) : Group α := ⟨B.run,B.x,Q.y,B.z+Q.z⟩

namespace Good
variable (h : B.Good K w)
include h

theorem bulky (positive : 0<B.z) : B.first R+2*g.d≤B.last R := by
  have := K.scales
  have := Nat.le_mul_of_pos_left g.period positive
  have := Nat.le_mul_of_pos_right (B.z*g.period) h.1.positive
  have := length B R
  omega

variable (h' : Q.Good K w) (join : B.last R=Q.first R)
include h' join

omit h' in
theorem consecutive (same : B.run=Q.run) : B.x+B.z*g.period=Q.x := by
  have e := join
  rw [last,first,←same] at e
  exact Nat.le_antisymm (h.1.pos_le.mp (Nat.le_of_eq e)) (h.1.pos_le.mp (Nat.le_of_eq e.symm))

theorem merged (same : B.run=Q.run) :
    (B.combine Q).Good K w ∧ (B.combine Q).first R=B.first R ∧
      (B.combine Q).last R=Q.last R := by
  have e := h.consecutive join same
  refine ⟨⟨h.1,?_⟩,rfl,?_⟩
  · dsimp only [combine]
    rw [same,h'.2,Nat.add_mul]
    omega
  · dsimp only [combine,last]
    rw [same,Nat.add_mul,←Nat.add_assoc,e]

theorem meet (different : B.run≠Q.run)
    (room : 0<B.z ∨ 0<Q.z ∨ B.first R+2*g.d≤Q.last R) : Meets K w B Q := by
  have := K.wide
  have := g.positive
  have early : B.run.Before Q.run := by
    by_cases eq : B.run.lo=Q.run.lo
    · exact (different (h.1.same_start h'.1 (by omega) (by omega) eq)).elim
    by_cases reverse : Q.run.Before B.run
    · have := h'.1.ordered h.1 (by omega) reverse
      have := h.bounds
      have := h'.bounds
      rcases room with l|r|_
      · have := h.bulky l;omega
      · have := h'.bulky r;omega
      · omega
    · unfold Run.Before at *
      omega
  exact ⟨h,h',early,join⟩

end Good

inductive Sequence (K : Control R) (w : Word α) : Group α → List (Group α) → Prop where
  | final {B : Group α} : B.Good K w → 0<B.z → Sequence K w B []
  | cons {B Q : Group α} {l : List (Group α)} : Meets K w B Q → 0<B.z →
      Sequence K w Q l → Sequence K w B (Q::l)

namespace Sequence
variable {l : List (Group α)} (seq' : Sequence K w Q l)
include seq'

theorem good : Q.Good K w := by cases seq' with | final a _ => exact a | cons a => exact a.left

theorem positive : 0<Q.z := by cases seq' <;> assumption

theorem join (h : B.Good K w) (pos : 0<B.z) (adjacent : B.last R=Q.first R) :
    ∃ A r, Sequence K w A r ∧ A.first R=B.first R ∧ endAt R A r=endAt R Q l := by
  by_cases same : B.run=Q.run
  · obtain ⟨valid,left,right⟩ := h.merged seq'.good adjacent same
    have positive : 0<(B.combine Q).z := by unfold combine;dsimp;omega
    refine ⟨B.combine Q,l,?_,left,?_⟩
    · cases seq' with
      | final => exact .final valid positive
      | cons m _ rest =>
        exact .cons ⟨valid,m.right,by change B.run.Before _; rw [same]; exact m.earlier,
          right.trans m.junction⟩ positive rest
    · cases l with
      | nil => exact right
      | cons => rfl
  · exact ⟨B,Q::l,.cons (h.meet seq'.good adjacent same (Or.inl pos)) pos seq',rfl,rfl⟩

theorem certify (small : ∀ X∈Q::l, X.Small g)
    (free : ∀ X Y, X∈Q::l → Y∈Q::l → X.run.Before Y.run → X.Free K) :
    Chain K w Q l := by
  induction seq' with
  | final good _ => exact .final good (small _ (by simp))
  | @cons B Q l m _ rest ih =>
    refine .cons m (small _ (by simp))
      (free B Q (by simp) (by simp) m.earlier) (m.right.many rest.positive) ?_
    exact ih (fun X h => small _ (List.mem_cons_of_mem _ h))
      (fun X Y a b => free X Y (List.mem_cons_of_mem _ a) (List.mem_cons_of_mem _ b))

end Sequence
end Group
end
end GSH.Mixed.Geom
