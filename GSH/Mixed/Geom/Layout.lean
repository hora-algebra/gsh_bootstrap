module

public import GSH.Mixed.Geom.Run
public import GSH.Mixed.Census

@[expose] public section

/-! Intrinsic enumeration, including passive supports. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α : Type} {g : RawScale} {R : Raw α g}
  {A B D : Run α} {w : Word α} {K : Control R} {L L' : Nat}

namespace Run

theorem Yes.extent (a : A.Yes R w L) (l : 0<L) :
    A.lo+L ≤ A.hi ∧ A.hi ≤ w.length := by
  have := a.inner l
  have := a.span
  have := a.offset
  exact ⟨by omega,a.support.right⟩

theorem Yes.same_start (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 2*g.d≤L) (lb : 2*g.d≤L') (e : A.lo=B.lo) : A=B := by
  have := g.positive
  have := a.extent (by omega)
  have := b.extent (by omega)
  exact a.unique b (by omega)

theorem Yes.ordered (a : A.Yes R w L) (b : B.Yes R w L')
    (lb : 2*g.d ≤ L') (o : A.Before B) : A.hi < B.lo+2*g.d := by
  have := g.positive
  have := b.extent (by omega)
  unfold Before at o
  by_cases t : A.hi < B.lo+2*g.d
  · exact t
  have := a.unique b (by omega)
  subst B
  omega

theorem Yes.ordered_aligned (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 0<L) (lb : 2*g.d ≤ L') (o : A.Before B) :
    A.stop R < B.start R + 2*g.d := by
  have := a.inner la
  have := b.offset
  have := a.ordered b lb o
  omega

theorem Yes.earlier (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 4*g.d≤L) (lb : 4*g.d≤L') :
    A.Before B ↔ A.start R < B.start R := by
  have := g.positive
  constructor
  · intro ord
    have := a.ordered_aligned b (by omega) (by omega) ord
    have := a.span
    omega
  · intro ord
    by_cases same : A.lo=B.lo
    · have := a.same_start b (by omega) (by omega) same
      subst B
      omega
    by_cases earlier : B.lo<A.lo
    · have := b.ordered_aligned a (by omega) (by omega) earlier
      have := b.span
      omega
    unfold Before
    omega

theorem Yes.active (a : R.Support w A.lo A.hi A.q A.f) (K : Control R)
    (active : K.kind (A.count R) ≠ .passive) : A.Yes R w (2*K.pre) := by
  have := K.onset _ active
  have := K.margins
  have := Nat.mod_le (A.count R) g.period
  have := Nat.le_mul_of_pos_right (A.count R) a.positive
  exact ⟨a,by omega⟩

theorem Yes.large (a : R.Support w A.lo A.hi A.q A.f) (K : Control R)
    (large : 200 ≤ R.top (A.count R)) : A.Yes R w (2*K.pre) := by
  have := Nat.le_trans (Nat.mul_le_mul_right g.base large) (R.lower _)
  have := K.margins
  have := Nat.le_mul_of_pos_right (A.count R) a.positive
  exact ⟨a,by omega⟩

end Run

namespace Control
variable (K : Control R) (w : Word α)

theorem enumeration (n : Nat) : ∃ l : List (Run α),
    (∀ b, b ∈ l ↔ b.Yes R w (2*K.pre) ∧ b.lo<n) ∧ l.Pairwise Run.Before := by
  induction n with
  | zero => exact ⟨[],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨xs,members,ordered⟩ := ih
    by_cases here : ∃ b : Run α, b.Yes R w (2*K.pre) ∧ b.lo=n
    · obtain ⟨b,active,place⟩ := here
      refine ⟨xs++[b],?_,?_⟩
      · intro a
        rw [List.mem_append,List.mem_singleton,members]
        constructor
        · rintro (⟨actual,short⟩|rfl)
          · exact ⟨actual,by omega⟩
          · exact ⟨active,by omega⟩
        · rintro ⟨test,le⟩
          by_cases old : a.lo<n
          · exact Or.inl ⟨test,old⟩
          · have := K.wide
            exact Or.inr (test.same_start active (by omega) (by omega) (by omega))
      · apply List.pairwise_append.mpr
        refine ⟨ordered,by simp,?_⟩
        intro a member b' eq
        rw [List.mem_singleton] at eq
        subst b'
        have := ((members a).mp member).2
        unfold Run.Before
        omega
    · refine ⟨xs,?_,ordered⟩
      intro a
      rw [members]
      have no : a.Yes R w (2*K.pre) → a.lo ≠ n := fun h e => here ⟨a,h,e⟩
      constructor
      · rintro ⟨h,small⟩
        exact ⟨h,by omega⟩
      · rintro ⟨h,small⟩
        exact ⟨h,by have := no h; omega⟩

def runs : List (Run α) := (K.enumeration w (w.length+1)).choose

theorem runs_sorted : (K.runs w).Pairwise Run.Before :=
  (K.enumeration w (w.length+1)).choose_spec.2

theorem mem_runs : A ∈ K.runs w ↔ A.Yes R w (2*K.pre) := by
  rw [runs,(K.enumeration w (w.length+1)).choose_spec.1]
  refine ⟨And.left,?_⟩
  intro h
  have := g.positive
  have := K.wide
  have := h.extent (by omega)
  exact ⟨h,by omega⟩

theorem barrier_run {s : Barrier} (h : s ∈ (R.layout w).barriers) :
    ∃ A ∈ K.runs w, A.lo=s.lo ∧ A.hi=s.hi ∧ 200 ≤ R.top (A.count R) ∧
      (s.bulky ↔ 1000 ≤ R.top (A.count R)) ∧ (s.bulky=false → (K.kind (A.count R)).hard) := by
  obtain ⟨q,f,h,large,bulky,hard⟩ := (R.mem w s).mp h
  refine ⟨⟨s.lo,s.hi,q,f⟩,(K.mem_runs w).mpr (Run.Yes.large h K large),
    rfl,rfl,large,bulky,?_⟩
  intro hs
  exact (K.agrees h large).mp (hard hs)

theorem hard_barrier (h : A ∈ K.runs w) (hard : (K.kind (A.count R)).hard) :
    ∃ b : Bool, ({lo:=A.lo,hi:=A.hi,bulky:=b} : Barrier) ∈ (R.layout w).barriers := by
  have a := ((K.mem_runs w).mp h).support
  have large := K.hards _ hard
  refine ⟨decide (1000 ≤ R.top (A.count R)),(R.mem w _).mpr
    ⟨A.q,A.f,a,large,decide_eq_true_iff,fun _ => (K.agrees a large).mpr hard⟩⟩

end Control
end
end GSH.Mixed.Geom
