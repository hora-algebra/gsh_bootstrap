module

public import GSH.Mixed.Core.ClockPast

@[expose] public section

/-!
Checking the two disjuncts in Section 13.3. A low trial may run
arbitrarily long, even to the putative end. If ordinary time
runs out, the post ending that same trial must be compulsory
and the extra terminal prescription is suppressed.
-/
set_option autoImplicit false
namespace GSH.Sites
open GSH.Recall
variable {s : Scale} {A : Type} {f : Nat → A}
  {T U : Raw s} {p r x : Nat}

/-- The beginning of the tested interval lies in the bounded
initial window. At the first failure earlier than the stop and
after a full period we have literal disagreement. -/
def Trial (s : Scale) (f : Nat → A) (stop p r : Nat) : Prop :=
  ∃ a q, a ≤ p+s.R ∧ 0 < q ∧ q < s.g ∧ Per f a r q ∧
    (a+q ≤ r → r < stop → f r ≠ f (r-q))

def settledTo (s : Scale) (p z : Nat) : Prop :=
  p+100000000*s.R+s.R ≤ z

def Suppress (B : Ends s f T) (r x : Nat) : Prop :=
  ∃ c, T.compulsory c ∧ c+4*s.R ≤ x ∧ B.br c=r ∧ place s c=x

structure Known (B : Ends s f T) (p r x : Nat) : Prop where
  through : r+100*s.g ≤ x
  anchor : ∃ z, T.signal z ∧ z+s.R ≤ x ∧ settledTo s p z ∧
    (settledTo s r z ∨ Suppress B r x)

namespace Ends
variable (B : Ends s f T) (M : Signals s f T)

include B M in
theorem ordinary_front (trial : Trial s f T.stop p r)
    (inside : T.line.ordinary p < T.stop) :
    r+s.δ ≤ T.line.probe p+10*s.R ∧ T.line.probe p+5*s.δ ≤ T.line.ordinary p := by
  let j := T.line.probe p
  have first : IsFirst T.line.site T.stop (T.theta p) j := search _ _ _
  have last : IsFirst T.line.site T.stop (j+5*s.δ) (T.line.ordinary p) := search _ _ _
  have := first.lower
  have := last.lower
  have := (T.threshold p).1
  refine ⟨?_,by change j+5*s.δ ≤ _; omega⟩
  change r+s.δ ≤ j+10*s.R
  by_cases close : r+s.δ ≤ j+10*s.R
  · exact close
  obtain ⟨a,q,_,pos,small,run,_⟩ := trial
  have use : T.site j := (T.detected _).mp (first.yes (by omega))
  exact False.elim (B.vacant M ⟨q,pos,small,run⟩ (by omega) (by omega) (by omega) use)

include B M in
theorem ordinary_ok (large : 1000000000*s.R ≤ s.δ)
    (trial : Trial s f T.stop p r) (inside : T.line.ordinary p < T.stop) :
    Known B p r (T.line.ordinary p) := by
  let j := T.line.ordinary p
  have first : IsFirst T.line.site T.stop (T.theta p) (T.line.probe p) := search _ _ _
  have last : IsFirst T.line.site T.stop (T.line.probe p+5*s.δ) j := search _ _ _
  have start := first.lower
  have use : T.site j := (T.detected _).mp (last.yes inside)
  have o : r+s.δ ≤ T.line.probe p+10*s.R ∧ T.line.probe p+5*s.δ ≤ j :=
    B.ordinary_front M trial inside
  have := (T.threshold p).1
  have := B.room
  change j < T.stop at inside
  obtain ⟨z,hz,_,_⟩ := B.witness M use inside
  change Known B p r j
  refine ⟨by omega,z,hz,by omega,?_,Or.inl ?_⟩ <;> unfold settledTo <;> omega

include B M in
theorem force_gap {c : Nat} (post : T.compulsory c)
    (old : T.site p) (after : p < place s c) :
    p+3*s.δ ≤ B.br c := by
  have := T.void (B.valid M) after old ⟨c,post,rfl⟩
  have := B.close _ (T.designated _ post)
  have := B.room
  have := s.enough
  unfold place at *
  omega

include M in
theorem already {c : Nat} (post : T.compulsory c)
    (old : T.site p) (after : p < place s c) (trial : Trial s f T.stop p r) :
    r ≤ B.br c := by
  by_cases ok : r ≤ B.br c
  · exact ok
  obtain ⟨a,q,_,pos,small,run,_⟩ := trial
  have := B.force_gap M post old after
  have := B.room
  have := s.enough
  have := (B.actual _ (T.designated _ post)).gap ⟨q,pos,small,run⟩ (by omega)
  omega

include M in
theorem same_break {c : Nat} (large : 1000000000*s.R ≤ s.δ)
    (post : T.compulsory c) (old : T.site p) (after : p < place s c)
    (inside : place s c < T.stop) (trial : Trial s f T.stop p r)
    (late : B.br c ≤ r+200000000*s.R) : B.br c=r := by
  have upper := B.already M post old after trial
  apply Nat.le_antisymm _ upper
  apply Nat.le_of_not_lt
  intro prior
  obtain ⟨a,q,_,pos,small,run,bad⟩ := trial
  obtain ⟨_,t,pt,lt,big⟩ := B.long _ post
  have := B.force_gap M post old after
  have := B.room
  have := B.close _ (T.designated _ post)
  unfold place at inside
  exact bad (by omega) (by omega) (extend pos pt (by omega) (by omega) prior run big)

include M in
theorem post_ok {c : Nat} (large : 1000000000*s.R ≤ s.δ)
    (post : T.compulsory c) (old : T.site p) (after : p < place s c)
    (inside : place s c < T.stop) (trial : Trial s f T.stop p r) :
    Known B p r (place s c) := by
  have use : T.site (place s c) := Or.inl ⟨c,T.designated _ post,rfl⟩
  obtain ⟨z,hz,lo,hi⟩ := B.witness M use inside
  have := B.force_gap M post old after
  have := B.already M post old after trial
  have := B.room
  have := B.close _ (T.designated _ post)
  unfold place at lo hi
  refine ⟨by unfold place; omega,z,hz,by unfold place; omega,by unfold settledTo; omega,?_⟩
  by_cases late : B.br c ≤ r+200000000*s.R
  · right
    exact ⟨c,post,by unfold place; omega,B.same_break M large post old after inside trial late,rfl⟩
  · left
    unfold settledTo
    omega

include M in
theorem next_ok (large : 1000000000*s.R ≤ s.δ)
    (old : T.site p) (inside : T.line.next p < T.stop)
    (trial : Trial s f T.stop p r) : Known B p r (T.line.next p) := by
  have after := T.line.next_adv p
  have live : p < T.line.bound := Nat.lt_trans after inside
  have form : T.line.next p = T.line.ordinary p ∨ T.line.next p = T.line.force p := by
    rw [Line.next,ite_eq_left live]
    omega
  rcases form with eq|eq
  · rw [eq] at inside ⊢
    exact B.ordinary_ok M large trial inside
  · have h : IsFirst T.line.post T.stop (p+1) (T.line.force p) := search _ _ _
    have k := (T.required _).mp (h.yes (by omega))
    obtain ⟨c,post,loc⟩ := k
    rw [eq,loc] at inside after ⊢
    exact B.post_ok M large post old after inside trial

end Ends

theorem Known.settled {B : Ends s f T} (k : Known B p r x) (same : PastData T U x) :
    (∀ j, j ≤ p+100000000*s.R → T.scalar j=U.scalar j) ∧
    ((∀ j, j ≤ r+100000000*s.R → T.scalar j=U.scalar j) ∨
      ∃ c, T.compulsory c ∧ U.compulsory c ∧ B.br c=r ∧ place s c=x) := by
  obtain ⟨z,hz,up,here,d⟩ := k.anchor
  unfold settledTo at here d
  refine ⟨fun j h => same.reset z up hz j (by omega),?_⟩
  rcases d with late|⟨c,post,prior,eq,loc⟩
  · exact Or.inl (fun j h => same.reset z up hz j (by omega))
  · exact Or.inr ⟨c,post,(same.choice _ prior).mp post,eq,loc⟩

end GSH.Sites
