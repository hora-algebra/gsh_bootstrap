module

public import GSH.Mixed.Geom.Control

@[expose] public section

/-! The ambient raw line uses natural indices at gaps. A Run is
an unverified tuple, identified uniquely by a sufficiently long
overlap once both supports have been certified. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

structure Run (α : Type) where
  lo : Nat
  hi : Nat
  q : Nat
  f : Line α

namespace Run
variable {α : Type} {g : RawScale} (A : Run α) (R : Raw α g)

def start := R.first A.f A.q A.lo
def count := R.count A.f A.q A.lo A.hi
def pos (i : Nat) := A.start R + i*A.q
def stop := A.pos R (A.count R)
def Yes (w : Word α) (L : Nat) : Prop :=
  R.Support w A.lo A.hi A.q A.f ∧ L ≤ A.count R * A.q

def Aligned (x : Nat) : Prop := ∃ i, i ≤ A.count R ∧ x = A.pos R i

def Before (B : Run α) : Prop := A.lo<B.lo

variable {A R} {w : Word α} {L L' i j x y : Nat} {B D : Run α}

@[simp] theorem pos_zero (A : Run α) (R : Raw α g) : A.pos R 0 = A.start R :=
  by simp [pos]

theorem pos_add (A : Run α) (R : Raw α g) (i j : Nat) :
    A.pos R (i+j) = A.pos R i + j*A.q := by
  simp only [pos,Nat.add_mul,Nat.add_assoc]

theorem pos_diff (A : Run α) (R : Raw α g) (h : i≤j) :
    A.pos R j = A.pos R i + (j-i)*A.q := by
  simpa only [Nat.add_sub_of_le h] using A.pos_add R i (j-i)

theorem pos_mono (h : i≤j) : A.pos R i ≤ A.pos R j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem pos_start (A : Run α) (R : Raw α g) (i : Nat) : A.start R ≤ A.pos R i :=
  Nat.le_add_right _ _

theorem Yes.support (a : A.Yes R w L) : R.Support w A.lo A.hi A.q A.f := a.1

theorem Yes.thin (a : A.Yes R w L) (s : L'≤L) : A.Yes R w L' :=
  ⟨a.1,Nat.le_trans s a.2⟩

theorem Yes.offset (a : A.Yes R w L) :
    A.lo ≤ A.start R ∧ A.start R < A.lo+A.q := a.1.offset

theorem Yes.small (a : A.Yes R w L) : A.q ≤ g.d := a.1.small

theorem Yes.positive (a : A.Yes R w L) : 0 < A.q := a.1.positive

theorem Yes.pos_strict (a : A.Yes R w L) (h : i<j) :
    A.pos R i < A.pos R j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h a.positive) _

theorem Yes.pos_le (a : A.Yes R w L) : A.pos R i ≤ A.pos R j ↔ i ≤ j := by
  constructor
  · intro le
    exact Nat.le_of_not_gt (fun lt => Nat.not_lt.mpr le (a.pos_strict lt))
  · exact pos_mono

theorem Yes.span (a : A.Yes R w L) : A.start R + L ≤ A.stop R :=
  Nat.add_le_add_left a.2 _

theorem Yes.inner (a : A.Yes R w L) (s : 0<L) :
    A.stop R ≤ A.hi ∧ A.hi < A.stop R+A.q := by
  have h := a.2
  unfold stop pos
  change A.start R + (A.hi - A.start R)/A.q*A.q ≤ A.hi ∧
    A.hi < A.start R + (A.hi - A.start R)/A.q*A.q + A.q
  have n : A.start R ≤ A.hi := by
    by_cases t : A.hi < A.start R
    · change L ≤ (A.hi - A.start R)/A.q*A.q at h
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt t)] at h
      omega
    omega
  have he := Nat.mod_add_div (A.hi-A.start R) A.q
  rw [Nat.mul_comm A.q] at he
  have := Nat.mod_lt (A.hi-A.start R) a.positive
  omega

theorem Yes.aligned (a : A.Yes R w L) (h : A.Aligned R x) :
    (x:Int)%A.q=(R.phase A.q A.f:Int)%A.q := by
  obtain ⟨i,_,rfl⟩ := h
  exact a.1.aligned i

theorem Aligned.bounds (h : A.Aligned R x) : A.start R ≤ x ∧ x ≤ A.stop R := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨A.pos_start R _,pos_mono hi⟩

theorem aligned_stop (A : Run α) (R : Raw α g) : A.Aligned R (A.stop R) :=
  ⟨_,Nat.le_refl _,rfl⟩

theorem aligned_start (A : Run α) (R : Raw α g) : A.Aligned R (A.start R) :=
  ⟨0,Nat.zero_le _,(pos_zero A R).symm⟩

theorem Yes.same (a : A.Yes R w L) (b : B.Yes R w L')
    (agree : A.f=B.f) (over : max A.lo B.lo < min A.hi B.hi) : A=B := by
  have q := Least.unique (a:=a.1.primitive) (b:=b.1.primitive) agree
  have lo : A.lo=B.lo := by
    by_cases le : A.lo<B.lo
    · refine False.elim (b.1.begins (by omega) ?_)
      rw [←agree]
      exact a.1.letters _ (by omega) (by omega)
    by_cases ge : B.lo<A.lo
    · refine False.elim (a.1.begins (by omega) ?_)
      rw [agree]
      exact b.1.letters _ (by omega) (by omega)
    omega
  have hi : A.hi=B.hi := by
    by_cases le : A.hi<B.hi
    · refine False.elim (a.1.ends (by have := b.1.right; omega) ?_)
      rw [agree]
      exact b.1.letters _ (by omega) (by omega)
    by_cases ge : B.hi<A.hi
    · refine False.elim (b.1.ends (by have := a.1.right; omega) ?_)
      rw [←agree]
      exact a.1.letters _ (by omega) (by omega)
    omega
  have eq : A.q=B.q := by omega
  cases A; cases B; simp_all

theorem Yes.unique (a : A.Yes R w L) (b : B.Yes R w L')
    (overlap : max A.lo B.lo+2*g.d ≤ min A.hi B.hi) : A=B := by
  have := g.positive
  exact a.same b (a.1.common b.1 overlap) (by omega)

theorem Yes.common (a : A.Yes R w L) (b : B.Yes R w L')
    (la : 0<L) (lb : 0<L') (different : A≠B)
    (ha : A.Aligned R x) (hb : B.Aligned R x)
    (ia : A.Aligned R y) (ib : B.Aligned R y) : x=y := by
  suffices ∀ x y : Nat, A.Aligned R x → B.Aligned R x →
      A.Aligned R y → B.Aligned R y → x<y → False by
    by_cases h : x<y
    · exact (this x y ha hb ia ib h).elim
    by_cases h' : y<x
    · exact (this y x ia ib ha hb h').elim
    omega
  intro x y h k i j lt
  have := h.bounds
  have := k.bounds
  have := i.bounds
  have := j.bounds
  have := a.offset
  have := b.offset
  have := a.inner la
  have := b.inner lb
  apply different
  refine a.same b (?_) (by omega)
  refine two_alignments (l:=(max A.lo B.lo : Nat)) (r:=(min A.hi B.hi : Nat))
    a.1.primitive.1 b.1.primitive.1 a.1.primitive.2.1 b.1.primitive.2.1 ?_
    (x:=x) (y:=y) (by omega) (by omega) (by omega)
    ((a.aligned h).trans (a.aligned i).symm)
    ((b.aligned k).trans (b.aligned j).symm)
  intro n l r
  exact (a.1.letters n (by omega) (by omega)).symm.trans (b.1.letters n (by omega) (by omega))

end Run
end
end GSH.Mixed.Geom
