module

public import GSH.Mixed.Geom.Recut

@[expose] public section

/-! Replacing an arbitrary history and truncating a legal suffix
at a first hard adds at most two clock lengths on any interval. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


namespace Carries

theorem of_episode (fin : F.Final)
    (old : WellFormed L (l++t)) (new : WellFormed L r) (tail : WellFormed L t) :
    Carries F (l++t) (r++(cutSeal t).1) (headAt l) (headAt r) := by
  have p := new.append tail
  have d := new.append tail.split.1
  have h := recut (F:=F) (w:=(cutSeal t).1) (v:=(cutSeal t).2) fin
    (l:=l) (by rw [combined];exact old) (by rw [combined];exact p) d
  rw [combined] at h
  exact h

variable (h : Carries F t u x y)
include h

theorem price (same : j+y=j'+x) (first : x≤j) (k : Nat) :
    (F.line u).clock s.δ (j'+k)+(F.line t).clock s.δ j ≤
    (F.line t).clock s.δ (j+k)+(F.line u).clock s.δ j'+2*s.δ := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    by_cases lo : 2*s.δ≤k
    · have e := h.rate (i:=j+k-x) (by omega)
      rw [show y+(j+k-x)=j'+k by omega,show x+(j+k-x)=j+k by omega] at e
      rw [←Nat.add_assoc,←Nat.add_assoc j,Line.clock_succ,Line.clock_succ]
      omega
    have := (F.line u).at_most s.δ (Nat.le_add_right j' (k+1))
    have := (F.line t).ordered s.δ (Nat.le_add_right j (k+1))
    omega

theorem short (same : j+y=j'+x) (first : x≤j) (h₀ : Short F t j k n) :
    Short F u j' k (n+2) := by
  unfold Short at *
  rw [Nat.add_mul]
  have := h.price same first k
  omega

end Carries
end
end GSH.Joining
