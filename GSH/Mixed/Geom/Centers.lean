module

public import GSH.Mixed.Geom.CenterPort

@[expose] public section

/-! Ordinary and designated centers, and the compulsory bit.
The designated choice depends on completed outputs, including
the first subsequent output for truncation. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V} {R : Raw α g} {s : GSH.Sites.Scale}
  {t : Tape α M D g.d} {x b b' c z : Nat} {k : Kind} {j : Fin (3*g.d+1)} {y : D}
  {p i n m : Nat}

namespace Tape
variable (T R s t)

def observed (x : Nat) := signal T R.letter t x

def broken (b : Nat) : Prop :=
  b ≤ (letters t).length ∧ Here s (observed T R t) b

def adjust (b : Nat) :=
  if h : Nonempty (Port t b) then (Classical.choice h).place
  else b - ordinaryOffset R (observed T R t) b (100*s.R)

def center (c : Nat) : Prop := ∃ b, broken T R s t b ∧ adjust T R s t b=c

def compulsory (c : Nat) : Prop :=
  ∃ b, broken T R s t b ∧ adjust T R s t b=c ∧ ∃ A : Port t b, A.forced

def br (c : Nat) : Nat :=
  if h : center T R s t c then h.choose else 0

variable {T R s t}

theorem Port.adjust_eq (A : Port t b) (h : WellFormed L t) (size : 10*g.d<L)
    (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale) :
    adjust T R s t b = A.place := by
  unfold adjust
  split
  next e => rw [Port.unique (Classical.choice e) A h size]
  next e => exact (e ⟨A⟩).elim

theorem adjust_close (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (t : Tape α M D g.d) (b : Nat) :
    b ≤ adjust T R s t b + 10*g.d ∧ adjust T R s t b ≤ b+3*g.d := by
  unfold adjust
  split
  next e => exact (Classical.choice e).close
  next _ =>
    have := ordinary_small R (observed T R t) b (100*s.R)
    omega

theorem broken.ordinary (_h : broken T R s t b)
    (no : ¬Nonempty (Port t b)) :
    adjust T R s t b = b - ordinaryOffset R (observed T R t) b (100*s.R) := by
  rw [adjust,dite_eq_right no]

theorem broken.center (h : broken T R s t b) : center T R s t (adjust T R s t b) :=
  ⟨_,h,rfl⟩

theorem compulsory.center (h : compulsory T R s t c) : center T R s t c := by
  obtain ⟨b,q,e,_⟩ := h
  exact ⟨b,q,e⟩

theorem center.br (h : center T R s t c) :
    broken T R s t (Tape.br T R s t c) ∧
    adjust T R s t (Tape.br T R s t c)=c := by
  rw [Tape.br,dite_eq_left h]
  exact h.choose_spec

theorem center.close (h : center T R s t c) (align : s.g=g.d+1) :
    Tape.br T R s t c ≤ c+10*s.g ∧ c ≤ Tape.br T R s t c+10*s.g := by
  have := h.br.2
  have := adjust_close T R s t (Tape.br T R s t c)
  omega

theorem center.within (h : center T R s t c) : c ≤ (letters t).length := by
  obtain ⟨b,⟨le,_⟩,rfl⟩ := h
  unfold adjust
  split
  next e => exact (Classical.choice e).bounds.2.2
  next _ => omega

theorem center.unique (h : center T R s t x) (h' : center T R s t z)
    (same : Tape.br T R s t x = Tape.br T R s t z) : x=z := by
  have := h.br.2
  rw [same,h'.br.2] at this
  exact this.symm

theorem broken.separate (l : broken T R s t b) (r : broken T R s t b')
    (size : Wide s g.d L) (near : b ≤ b'+30*g.d) (near' : b' ≤ b+30*g.d) : b=b' := by
  have := size.room
  have := size.align
  by_cases o : b<b'
  · have := l.2.gap.separate r.2.gap o
    omega
  by_cases o : b'<b
  · have := r.2.gap.separate l.2.gap o
    omega
  omega

theorem broken.br_eq (h : broken T R s t b) (size : Wide s g.d L) :
    br T R s t (adjust T R s t b) = b := by
  obtain ⟨z,e⟩ := h.center.br
  have := adjust_close T R s t b
  have := adjust_close T R s t (br T R s t (adjust T R s t b))
  exact z.separate h size (by omega) (by omega)

theorem compulsory.long (h : compulsory T R s t c) (ok : WellFormed L t) (size : Wide s g.d L) :
    8*s.δ ≤ br T R s t c ∧ GSH.Sites.Low s (observed T R t)
      (br T R s t c-8*s.δ) (br T R s t c) := by
  obtain ⟨b,broke,rfl,A,_⟩ := h
  rw [broke.br_eq size]
  exact (A.slot ok size).resolve_right (fun no => no broke.2.gap)

end Tape
end
end GSH.Mixed.Geom
