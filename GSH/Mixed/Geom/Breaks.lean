module

public import GSH.Mixed.Geom.Presence

@[expose] public section

/-! Forced breaks of nonempty supports. The tests are simultaneous.
At a true end the formal marker alone is sufficient. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Sites GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {d L : Nat}
  {t : Tape α M D d} {x b z : Nat}
  {p i n m : Nat} {T : Action α M V} {a : α} {s : GSH.Sites.Scale}

namespace Clean
variable {f : Nat → Decorated α M} {l r : Nat}

theorem first_failure (pos : 0<p) (space : l+p ≤ r) (start : Clean f l r p)
    (last : ¬ Clean f l (r+n+1) p) :
    ∃ b, r ≤ b ∧ b ≤ r+n ∧ Clean f l b p ∧ f b ≠ f (b-p) := by
  induction n generalizing r with
  | zero =>
    exact ⟨r,Nat.le_refl _,Nat.le_refl _,start,fun h => last (start.more pos space h)⟩
  | succ n ih =>
    by_cases extend : f r=f (r-p)
    · obtain ⟨b,lo,hi,clean,fail⟩ := ih (r:=r+1) (by omega) (start.more pos space extend)
        (by rw [show r+1+n=r+(n+1) by omega]; exact last)
      exact ⟨b,by omega,by omega,clean,fail⟩
    · exact ⟨r,Nat.le_refl _,by omega,start,extend⟩

end Clean

structure Here (s : GSH.Sites.Scale) (f : Nat → Decorated α M) (b : Nat) : Prop where
  gap : Break s f b
  clean : Unmarked f (b-100*s.R) b

namespace Tape

theorem Active.no_continuation (h : Active t x) (lo : 3*d ≤ n)
    (pos : 0 < p) (small : p ≤ d) :
    ¬ Clean (signal T a t) (x-n) (x+10*d+1) p := by
  intro c
  have raw := c.congr (h:=base T a t) (fun i l r => (signal_unmarked (c.unmarked i l r)).1)
  have extra : bridge T a t x :=
    ⟨h,p,pos,small,raw.inside (by omega) (Nat.le_refl _)⟩
  have u := c.unmarked x (by omega) (by omega)
  rw [signal,ite_eq_left extra] at u
  contradiction

theorem Active.failure (h : Active t x) (ok : WellFormed L t)
    (lo : 3*d ≤ n) (hi : n < L) (T : Action α M V) (a : α) :
    ∃ b p, x ≤ b ∧ b ≤ x+10*d ∧ b ≤ (letters t).length ∧ 0<p ∧ p≤d ∧
      Clean (signal T a t) (x-n) b p ∧ signal T a t b ≠ signal T a t (b-p) := by
  obtain ⟨p,pos,small,start⟩ := h.signal_pure ok hi T a
  have before := h.before ok
  obtain ⟨b,early,late,c,k⟩ := Clean.first_failure pos (by omega) start
    (h.no_continuation lo pos small)
  have bound : b ≤ (letters t).length := by
    have last := h.bounds
    unfold width at last
    by_cases bOk : b ≤ (letters t).length
    · exact bOk
    exact (signal_end (Nat.le_refl _) (c.unmarked (letters t).length (by omega) (by omega))).elim
  exact ⟨b,p,early,late,bound,pos,small,c,k⟩

theorem Active.here (h : Active t x) (ok : WellFormed L t)
    (T : Action α M V) (a : α) (cap : s.g=d+1)
    (wide : 100*s.R ≤ n) (hi : n < L) :
    ∃ b, x ≤ b ∧ b ≤ x+10*d ∧ b ≤ (letters t).length ∧
      Here s (signal T a t) b ∧ Low s (signal T a t) (x-n) b := by
  have := s.large
  have := h.before ok
  obtain ⟨b,p,early,late,full,pos,small,c,k⟩ := h.failure ok (by omega) hi T a
  have last := c.inside (u:=b-100*s.R) (by omega) (Nat.le_refl _)
  exact ⟨b,early,late,full,
    ⟨⟨by omega,p,pos,by omega,last.period,k⟩,last.unmarked⟩,p,pos,by omega,c.period⟩

/-- A natural mismatch in the first ten d letters suppresses the
supplementary mark, independently of other prospective marks. -/
theorem no_extra (old : 3*d ≤ x) (pos : 0 < p) (small : p ≤ d)
    (left : x ≤ b) (right : b ≤ x+10*d) (pure : Per (base T a t) (x-3*d) b p)
    (fail : base T a t b ≠ base T a t (b-p)) :
    ¬ bridge T a t x := by
  rintro ⟨_,q,hq,sq,c⟩
  exact fail (GSH.Sites.extend (a:=x-3*d) (u:=x-3*d) (b:=b) (v:=x+10*d+1) pos hq (by omega) (by omega) (by omega) pure c.period)

end Tape
end
end GSH.Mixed.Geom
