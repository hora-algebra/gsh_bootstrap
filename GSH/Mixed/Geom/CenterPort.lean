module

public import GSH.Mixed.Geom.Ordinary

@[expose] public section

/-! The pending alignment is truncated at the first completed
output of the suffix, even an output at the same letter gap. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {d L : Nat} {g : RawScale} {R : Raw α g}
  {t u v r : Tape α M D d} {x b z : Nat} {k : Kind} {j : Fin (3*d+1)} {y : D}
  {p i n m : Nat} {T : Action α M V} {a : α} {s : GSH.Sites.Scale}

structure Wide (s : GSH.Sites.Scale) (d L : Nat) : Prop where
  align : s.g=d+1
  room : 100*s.g ≤ s.R
  large : 1000000000*s.R ≤ s.δ
  long : 1000*s.δ ≤ L

namespace Wide

theorem facts (w : Wide s d L) : 0 < s.R ∧ 0 < s.δ ∧ 100*d < s.R ∧ 10*d<L ∧
    8*s.δ < L ∧ 100*s.R ≤ 8*s.δ := by
  have := w.align
  have := w.room
  have := w.large
  have := w.long
  omega

end Wide

namespace Tape

def delay : Tape α M D d → Nat
  | [] => 0
  | .letter _ :: t => delay t + 1
  | .output .. :: _ => 0
  | _ :: t => delay t

theorem delay_le (t : Tape α M D d) : delay t ≤ (letters t).length := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons s t ih =>
    cases s <;> simp [delay,letters,Symbol.literal] at * <;> exact ih

theorem delay_append (u v : Tape α M D d) :
    delay u ≤ delay (u++v) ∧ delay (u++v) ≤ delay u + delay v := by
  induction u with
  | nil => simp [delay]
  | cons s t ih =>
    cases s <;> simp only [List.cons_append,delay] <;> omega

theorem delay_clear (h : NoExit u) (v : Tape α M D d) :
    delay (u++v) = (letters u).length + delay v := by
  induction u with
  | nil => simp [letters]
  | cons s t ih =>
    have no : NoExit t := by
      intro x k j y r e
      exact h (e.prepend [s])
    have := ih no
    cases s with
    | output j k y => exact (h (k:=k) (j:=j) (y:=y) (r:=t) (x:=0) ⟨[],rfl,rfl⟩).elim
    | _ => simp only [List.cons_append,delay,letters,List.filterMap_cons,Symbol.literal,
          List.length_cons] at * <;> omega

theorem delay_plain (w : Word α) (t : Tape α M D d) :
    delay (plain w++t) = w.length + delay t := by
  rw [delay_clear (NoExit.plain _),letters_plain]

theorem delay_frame (f : Frame α M D d) (t : Tape α M D d) :
    delay (f.emit++t) = f.writing.length := by
  rw [Frame.emit,List.append_assoc,delay_clear (NoExit.interior _),Frame.letters_interior]
  simp [Frame.closing,delay]

theorem Finished.delay_bound (h : Finished t x k j y r) : delay t ≤ x := by
  obtain ⟨u,e,l⟩ := h
  have bound := (delay_append u (.output j k y::r)).2
  rw [e]
  rw [delay,Nat.add_zero] at bound
  have := delay_le u
  unfold width at l
  omega

structure Port (t : Tape α M D d) (b : Nat) where
  x : Nat
  k : Kind
  j : Fin (3*d+1)
  data : D
  rest : Tape α M D d
  read : Finished t x k j data rest
  active : k ≠ .passive
  lower : x ≤ b
  upper : b ≤ x+10*d

namespace Port
variable (A : Port t b)

def forced : Prop := A.k.right ∧ A.k.hard=false
def place := A.x + min A.j.val (delay A.rest)

theorem bounds : A.x ≤ A.place ∧ A.place ≤ A.x+3*d ∧ A.place ≤ (letters t).length := by
  have := A.j.isLt
  have := delay_le A.rest
  have e := A.read.width_eq
  unfold width at e
  unfold place
  omega

theorem close : b ≤ A.place + 10*d ∧ A.place ≤ b + 3*d := by
  have := A.bounds
  have := A.lower
  have := A.upper
  omega

theorem unique (B : Port t b) (h : WellFormed L t) (size : 10*d<L) : A=B := by
  have := A.lower
  have := A.upper
  have := B.lower
  have := B.upper
  obtain ⟨x,k,j,y,r⟩ := A.read.same B.read h A.active B.active (by omega) (by omega)
  have eq : A.x=B.x := by omega
  cases A
  cases B
  simp_all

include A in
theorem slot (h : WellFormed L t) (space : Wide s d L) :
    (8*s.δ ≤ b ∧ GSH.Sites.Low s (signal T a t) (b-8*s.δ) b) ∨
    ¬ GSH.Sites.Break s (signal T a t) b := by
  have w := space.facts
  have pos := space.align
  have act := A.read.active A.active
  have left := act.before h
  have lo := A.lower
  have hi := A.upper
  obtain ⟨b',l',u',_,here,low⟩ := act.here h T a pos (n:=8*s.δ) w.2.2.2.2.2 w.2.2.2.2.1
  by_cases br : GSH.Sites.Break s (signal T a t) b
  · have e : b=b' := by
      by_cases before : b<b'
      · have := br.separate here.gap before
        omega
      by_cases after : b'<b
      · have := here.gap.separate br after
        omega
      omega
    subst b'
    exact Or.inl ⟨by omega,low.inside (by omega) (Nat.le_refl _)⟩
  · exact Or.inr br
end Port
end Tape
end
end GSH.Mixed.Geom
