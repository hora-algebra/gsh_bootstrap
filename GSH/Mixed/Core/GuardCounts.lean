module

public import GSH.Mixed.Core.Band
public import GSH.Mixed.Core.Literals

@[expose] public section

/-!
From literal stretches to cost and to actual visits. No lower
step bound for arbitrary general shortenings is used to turn
a long cost interval into many actual visits.
-/
set_option autoImplicit false
namespace GSH.Recall
variable {A : Line} {δ g a b n L T : Nat}

/-- A site in every complete length-L window of the strip. -/
def Windows (A : Line) (a b L : Nat) : Prop :=
  ∀ j, a ≤ j → j+L ≤ b → ∃ x, A.site x ∧ j ≤ x ∧ x < j+L

namespace Windows
variable (windows : Windows A a b L) (metric : A.Measured δ g)
include windows metric

theorem chain (inside : b ≤ A.bound) (use : a+(n+1)*L ≤ b) :
    ∃ x, A.site x ∧ a+n*L ≤ x ∧ x < a+(n+1)*L ∧
      A.clock δ a+n*g ≤ A.clock δ x := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,Nat.zero_mul,Nat.one_mul,Nat.add_zero] at *
    obtain ⟨x,hx,lo,hi⟩ := windows a (Nat.le_refl _) use
    exact ⟨x,hx,lo,hi,A.ordered δ lo⟩
  | succ n ih =>
    rw [Nat.succ_mul n.succ L,← Nat.add_assoc] at use
    change a+(n+1)*L+L ≤ b at use
    obtain ⟨x,hx,_,up,amt⟩ := ih (by omega)
    obtain ⟨y,hy,lo,hi⟩ := windows (a+n.succ*L) (by omega) use
    change a+(n+1)*L ≤ y at lo
    change y < a+(n+1)*L+L at hi
    have := metric.gap (show x < y by omega) (by omega) hx hy
    rw [Nat.succ_mul n.succ L,Nat.succ_mul n g,← Nat.add_assoc]
    exact ⟨y,hy,lo,hi,by omega⟩

theorem enough (inside : b ≤ A.bound)
    (reach : a+(T*δ/g+2)*L ≤ b) : A.clock δ a+T*δ < A.clock δ b := by
  have gap : T*δ < (T*δ/g+1)*g := (Nat.div_lt_iff_lt_mul metric.positive).mp (by omega)
  obtain ⟨x,_,_,hi,amt⟩ := windows.chain metric inside (n:=T*δ/g+1) reach
  change x < a+(T*δ/g+2)*L at hi
  have := A.ordered δ (show x ≤ b by omega)
  omega
end Windows

namespace Path
variable (P : Path A)

theorem many (metric : A.Measured δ g)
    (long : A.clock δ a+(300+100*n)*δ < A.clock δ b)
    (begins : P.cost δ 0 ≤ A.clock δ a+100*δ)
    (through : A.clock δ b ≤ P.cost δ P.last+100*δ) :
    ∃ j, j+n ≤ P.last ∧ ∀ k, j ≤ k → k ≤ j+n → a < P.time k ∧ P.time k < b := by
  rw [Nat.add_mul,Nat.mul_assoc 100] at long
  obtain ⟨j,live,lower,upper,_⟩ := P.crossing metric (T:=A.clock δ a+100*δ)
    (Nat.le_refl P.last) begins (by omega)
  have space : j+n ≤ P.last := by
    by_cases ok : j+n ≤ P.last
    · exact ok
    have := Nat.mul_le_mul_right δ (show P.last-j ≤ n by omega)
    have := P.cost_upper metric live (Nat.le_refl _)
    omega
  refine ⟨j,space,?_⟩
  intro k lo hi
  have inWord : k ≤ P.last := by omega
  have up := P.cost_upper metric lo inWord
  have dn := P.monotone δ lo inWord
  have := Nat.mul_le_mul_right δ (show k-j ≤ n by omega)
  have := metric.pos
  constructor
  · apply Nat.lt_of_not_le
    intro bad
    have lim : P.cost δ k ≤ A.clock δ a := A.ordered δ bad
    omega
  · apply Nat.lt_of_not_le
    intro bad
    have lim : A.clock δ b ≤ P.cost δ k := A.ordered δ bad
    omega
end Path

end GSH.Recall

namespace GSH.Sites.Minima
open GSH.Recall
variable {s : Scale} {A : Type} {f : Nat → A} {a b M L T endCut : Nat}
    {guide : Alignment A} {R : Raw s}
    (C : Coding A)

theorem windows (rule : Canonical s guide) (enough : Reach s C M L)
    (clear : NoPower s f guide M a b) (full : b ≤ R.stop) (room : R.stop ≤ endCut)
    (spec : ∀ z, R.signal z ↔ active s C f endCut z) : Windows R.line a b L := by
  intro j lo hi
  obtain ⟨x,hx,_,_⟩ := site C rule enough (clear.sub lo hi) (by omega) room spec
  exact ⟨x,hx,by omega,by omega⟩

theorem strip (rule : Canonical s guide) (enough : Reach s C M L)
    (clear : NoPower s f guide M a b) (full : b ≤ R.stop) (room : R.stop ≤ endCut)
    (spec : ∀ z, R.signal z ↔ active s C f endCut z)
    (B : Ends s f R) (reach : a+(T*s.δ/s.g+2)*L ≤ b) :
    R.line.clock s.δ a+T*s.δ < R.line.clock s.δ b := by
  have w := windows C rule enough clear full room spec
  exact w.enough (R.measured (B.valid (actual C B.room room spec))) full reach

theorem along (rule : Canonical s guide) (enough : Reach s C M L)
    (clear : NoPower s f guide M a b) (full : b ≤ R.stop) (room : R.stop ≤ endCut)
    (spec : ∀ z, R.signal z ↔ active s C f endCut z)
    (B : Ends s f R) (reach : a+(T*s.δ/s.g+2)*L ≤ b)
    (P : Path R.line) (n : Nat) (budget : 300+100*n ≤ T)
    (begins : P.cost s.δ 0 ≤ R.line.clock s.δ a+100*s.δ)
    (through : R.line.clock s.δ b ≤ P.cost s.δ P.last+100*s.δ) :
    ∃ j, j+n ≤ P.last ∧ ∀ k, j ≤ k → k ≤ j+n → a < P.time k ∧ P.time k < b := by
  have ample := strip C rule enough clear full room spec B reach
  have := Nat.mul_le_mul_right s.δ budget
  exact P.many (R.measured (B.valid (actual C B.room room spec))) (by omega) begins through

end GSH.Sites.Minima
